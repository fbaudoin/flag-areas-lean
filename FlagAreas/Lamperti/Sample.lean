module

public import FlagAreas.Lamperti.Grid

/-! Sampling event identities. Only the active trading event needs an adapted version. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Clock
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Lamperti

open FlagAreas.Euclidean
open scoped ComplexConjugate

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}
    {r t s a : ℝ} {z : Row n} {G : Ω → Pinned.Path n}

variable {T : ℝ} {M : ℝ → Ω → ℂ} {ℱ : Filtration ℝ≥0 m}
    {U V : Ω → ℝ} {A : Set Ω} {N j : ℕ}

def Active (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (A : Set Ω) (U V : Ω → ℝ) :=
  ∀ s : ℝ, 0 ≤ s → ∃ E, MeasurableSet[ℱ s.toNNReal] E ∧
    E =ᵐ[P] {w | w ∈ A ∧ U w ≤ s ∧ s < V w}

def stepGain (M : ℝ → Ω → ℂ) (A : Set Ω) (U V : Ω → ℝ) (T : ℝ) (N j : ℕ) (w : Ω) :=
  A.indicator (fun y => M (roundUp T N (V y) j) y - M (roundUp T N (U y) j) y) w

theorem Fair.discrete (h : Fair P ℱ M) (ha : Active P ℱ A U V)
    (hu : ∀ w, 0 ≤ U w) (hv : ∀ w, U w ≤ V w) (ht : 0 ≤ T) (N j : ℕ) :
    Integrable (stepGain M A U V T N j) P ∧ ∫ w, stepGain M A U V T N j w ∂P = 0 := by
  induction j with
  | zero => have he : stepGain M A U V T N 0 = 0 := by ext w; simp [stepGain,roundUp]
            simp [he]
  | succ j ih =>
    let s := grid T N j
    let t := grid T N (j+1)
    have hs : 0 ≤ s := by unfold s grid;positivity
    have hst : s ≤ t := by unfold s t;rw [grid_next];exact le_add_of_nonneg_right (by positivity)
    obtain ⟨E,hE,he⟩ := ha s hs
    have hE' := ℱ.le _ _ hE
    let g (w : Ω) := M t w - M s w
    have hi : Integrable g P := (h.int _ (hs.trans hst)).sub (h.int _ hs)
    have heq : stepGain M A U V T N (j+1) =ᵐ[P] stepGain M A U V T N j + E.indicator g := by
      filter_upwards [he] with w hw
      have hh := round_step ht (hu w) M w N j
      have hh' := round_step ht ((hu w).trans (hv w)) M w N j
      change w ∈ E ↔ w ∈ A ∧ U w ≤ s ∧ s < V w at hw
      by_cases hw' : w ∈ A
      · simp only [stepGain,Pi.add_apply,indicator,g,ite_true,hw,hw',true_and]
        change _ = (if s < U w then M t w - M s w else 0) at hh
        change _ = (if s < V w then M t w - M s w else 0) at hh'
        rcases lt_or_ge s (U w) with H|H
        · simp only [H,H.trans_le (hv w),not_le.mpr H,false_and,ite_false] at hh hh' ⊢
          linear_combination hh' - hh
        · simp only [not_lt.mpr H,ite_false,H,true_and] at hh ⊢
          linear_combination hh' - hh
      simp [stepGain,hw',show w ∉ E from mt hw.mp (fun h => hw' h.1)]
    refine ⟨(ih.1.add (hi.indicator hE')).congr heq.symm,?_⟩
    rw [integral_congr_ae heq,integral_add' ih.1 (hi.indicator hE'),ih.2,zero_add,
      integral_indicator hE']
    unfold g
    rw [integral_sub (h.int _ (hs.trans hst)).restrict (h.int _ hs).restrict,h.event hs hst hE,sub_self]

def Dominated (P : Measure Ω) (M : ℝ → Ω → ℂ) :=
  ∀ T : ℝ, 0 ≤ T → ∃ D : Ω → ℝ, Integrable D P ∧
    ∀ᵐ w ∂P, ∀ s ∈ Icc 0 T, ‖M s w‖ ≤ D w

def MeanZero (P : Measure Ω) (f : Ω → ℂ) :=
  Integrable f P ∧ ∫ w, f w ∂P = 0

theorem MeanZero.limit {F : ℕ → Ω → ℂ} {f : Ω → ℂ} {D : Ω → ℝ}
    (h : ∀ N, MeanZero P (F N)) (hd : Integrable D P)
    (hb : ∀ N, ∀ᵐ w ∂P, ‖F N w‖ ≤ D w)
    (hl : ∀ᵐ w ∂P, Tendsto (fun N => F N w) atTop (𝓝 (f w))) :
    MeanZero P f := by
  have hm := fun N => (h N).1.aestronglyMeasurable
  refine ⟨hd.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl) ?_,
    tendsto_nhds_unique (tendsto_integral_of_dominated_convergence D hm hd hb hl) ?_⟩
  · filter_upwards [hl,ae_all_iff.mpr hb] with w hw hw'
    exact le_of_tendsto hw.norm (.of_forall hw')
  exact tendsto_const_nhds.congr' (.of_forall fun N => (h N).2.symm)

def gain (A : Set Ω) (U V : Ω → ℝ) (M : ℝ → Ω → ℂ) :=
  A.indicator (fun x => M (V x) x - M (U x) x)

theorem Fair.sample (h : Fair P ℱ M) (hd : Dominated P M) (ha : Active P ℱ A U V)
    (hu : ∀ w, 0 ≤ U w) (hv : ∀ w, U w ≤ V w) (ht : 0 ≤ T) :
    MeanZero P (gain A (fun x => min T (U x)) (fun x => min T (V x)) M) := by
  unfold gain
  obtain ⟨D,hD,he⟩ := hd T ht
  have H := h.discrete ha hu hv ht
  have H' := fun w => (hu w).trans (hv w)
  refine MeanZero.limit (F := fun N => stepGain M A U V T N N)
    (fun N => H N N) (D := fun w => D w + D w) (hD.add hD) ?_ ?_
  · intro N
    filter_upwards [he] with w hw
    unfold stepGain
    by_cases hw' : w ∈ A
    · rw [indicator_of_mem hw']
      exact (norm_sub_le _ _).trans (add_le_add (hw _ (round_mem ht (H' w) N))
        (hw _ (round_mem ht (hu w) N)))
    rw [indicator_of_notMem hw',norm_zero]
    have hn := (norm_nonneg _).trans (hw 0 ⟨le_rfl,ht⟩)
    exact add_nonneg hn hn
  · filter_upwards with w
    by_cases hw : w ∈ A
    · simp only [stepGain,indicator_of_mem hw]
      exact ((h.cont w).continuousAt.tendsto.comp (round_limit ht (H' w))).sub
        ((h.cont w).continuousAt.tendsto.comp (round_limit ht (hu w)))
    simp only [stepGain,indicator_of_notMem hw]
    exact tendsto_const_nhds

end FlagAreas.Lamperti
