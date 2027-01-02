module

public import FlagAreas.Return.Tail

/-! Windows on the continuous path space of a closed time interval. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Return

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge Spectral
open scoped FlagAreas.Normal
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}


variable {A : Set (Pinned.Path n)} {E : Set (ℝ≥0 → Row n)} {D : Set (Row n)}
    [IsProbabilityMeasure R]
open Doob (Past history observed)


abbrev Window (n : ℕ) (T : ℝ) := C(Icc (0:ℝ) T, Row n)

variable {T : ℝ}

def window (s : ℝ) (γ : Pinned.Path n) : Window n T :=
  ⟨fun i => position (min s i) γ,
    (γ.continuous.comp (continuous_const.min continuous_subtypeVal)).fst⟩

theorem window_meas (s : ℝ) : Measurable (window (n := n) (T := T) s) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => Doob.pos_meas _

theorem window_set {F : Set (Window n T)} (hF : MeasurableSet F) :
    ∃ E : Set (ℝ≥0 → Row n), MeasurableSet E ∧
      ∀ (x : ℝ≥0 → Row n) (γ : Window n T),
        (∀ i, x ⟨i.val,i.property.1⟩ = γ i) → (x ∈ E ↔ γ ∈ F) := by
  let read (γ : Window n T) (i : Icc (0:ℝ) T) := γ i
  let a := MeasurableSpace.comap read inferInstance
  have hi : (ContinuousMap.measurableSpace : MeasurableSpace (Window n T)) ≤ a := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    apply iSup_le
    intro t V hv
    obtain ⟨U,hU,rfl⟩ := hv
    exact ⟨_,measurable_pi_apply t hU,rfl⟩
  obtain ⟨D,hD,rfl⟩ := hi F hF
  let g (x : ℝ≥0 → Row n) (i : Icc (0:ℝ) T) := x ⟨i.val,i.property.1⟩
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  refine ⟨_,hg hD,fun x γ h => ?_⟩
  change g x ∈ D ↔ read γ ∈ D
  rw [show g x = read γ from funext h]

def stopAt (hT : 0 ≤ T) (s : ℝ) (i : Icc (0:ℝ) T) : Icc (0:ℝ) T :=
  ⟨max 0 (min s i),le_max_left _ _,max_le hT ((min_le_right _ _).trans i.2.2)⟩

def stopped (hT : 0 ≤ T) (s : ℝ) (γ : Window n T) : Window n T :=
  ⟨γ ∘ stopAt hT s,γ.continuous.comp (by unfold stopAt;fun_prop)⟩

theorem stopped_meas (hT : 0 ≤ T) (s : ℝ) : Measurable (stopped (n := n) hT s) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => ContinuousMap.measurable_eval _

def realization (T : ℝ) (F : SamplePair n → Window n T) (P : Measure (SamplePair n)) :=
  Measurable F ∧ ∀ᵐ w ∂P, ∀ i, F w i = loop (T/2) i w

theorem realize {P : Measure (SamplePair n)} (h : LoopLaw P b T z) :
    ∃ F, realization T F P := by
  have he : ∀ᵐ w ∂P, Continuous (fun i : Icc (0:ℝ) T => loop (T/2) i w) :=
    h.paths.mono fun w hw => hw.2.2.1.comp continuous_subtypeVal
  obtain ⟨E,hE,hm,h₀⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  classical
  let F (w : SamplePair n) : Window n T := if h : w ∈ E then 0 else
    ⟨fun i => loop (T/2) i w,of_not_not fun h' => h (hE h')⟩
  refine ⟨F,ContinuousMap.measurable_iff_eval.mpr fun i => ?_,?_⟩
  · have H : (fun w => F w i) = Eᶜ.indicator (loop (T/2) i) := by
      funext w
      by_cases hw : w ∈ E <;> simp [F,hw]
    rw [H]
    exact (loop_meas _ _).indicator hm.compl
  filter_upwards [show ∀ᵐ w ∂P, w ∉ E by simpa [ae_iff] using h₀] with w hw i
  simp [F,hw]


variable {ι : Type*} {l : Filter ι} {B : ι → Set (Row n)}

theorem window_limit [IsFiniteMeasure μ] (ref : Reference μ)
    (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (hs : 0 ≤ s) (hst : s < T)
    (h : Shrinks l B z) {F : SamplePair n → Window n T}
    (hF : realization T F (bridge μ b T z R)) {D : Set (Window n T)} (hD : MeasurableSet D) :
    Tendsto (fun i => R.real (position T ⁻¹' B i ∩ window s ⁻¹' D) /
      R.real (position T ⁻¹' B i)) l
      (𝓝 ((bridge μ b T z R).real ((stopped (hs.trans hst.le) s ∘ F) ⁻¹' D))) := by
  obtain ⟨E,hE,H⟩ := window_set hD
  have he : history s ⁻¹' E = window s ⁻¹' D := by
    ext γ
    exact H _ _ (fun _ => rfl)
  have he' : observed (T/2) s ⁻¹' E =ᵐ[bridge μ b T z R]
      (stopped (hs.trans hst.le) s ∘ F) ⁻¹' D := by
    filter_upwards [hF.2] with w hw
    apply H
    intro i
    change loop (T/2) (min s i.val) w = F w (stopAt _ s i)
    rw [hw]
    simp only [stopAt,max_eq_right (le_min hs i.property.1)]
  rw [← he,← measureReal_congr he']
  exact history_limit ref hn hb p hz hs hst hE h

theorem stopped_limit (hT : 0 ≤ T) (γ : Window n T) :
    Tendsto (fun k => stopped hT (T-shortTime k) γ) atTop (𝓝 γ) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hd,H⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) (ε/2) (half_pos he)
  have h := (NNReal.continuous_coe.tendsto (0 : ℝ≥0)).comp short_limit
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ≥0).val < δ from hd))] with k hk
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  apply (ContinuousMap.dist_le (half_pos he).le).mpr
  intro i
  apply le_of_lt
  apply H
  change dist (max 0 (min (T-(shortTime k:ℝ)) i.val)) i.val < δ
  change (shortTime k : ℝ) < δ at hk
  rw [Real.dist_eq,abs_lt]
  have hi := i.property
  constructor
  · have h1 : i.val-δ < min (T-(shortTime k:ℝ)) i.val := lt_min (by linarith [hi.2]) (by linarith)
    linarith [le_max_right (0:ℝ) (min (T-(shortTime k:ℝ)) i.val)]
  · have h1 := max_le hi.1 (min_le_right (T-(shortTime k:ℝ)) i.val)
    linarith


theorem backward_cont (a : ℝ≥0) (γ : Pinned.Path n) : Continuous (backward a γ) :=
  (γ.continuous.comp (continuous_const.sub
    (continuous_const.min NNReal.continuous_coe))).fst

theorem near_end (a δ : ℝ≥0) (hδ : δ ≤ a) {ε : ℝ}
    (γ : Pinned.Path n) (h : backward a γ ∉ fast δ ε)
    {s : ℝ} (hs : s ∈ Icc ((a:ℝ)+a-δ) ((a:ℝ)+a)) :
    dist (position s γ) (position ((a:ℝ)+a) γ) ≤ ε := by
  let i : ℝ≥0 := ⟨(a:ℝ)+a-s,sub_nonneg.mpr hs.2⟩
  have hi : i ≤ δ := NNReal.coe_le_coe.mp (by change (a:ℝ)+a-s ≤ δ;linarith [hs.1])
  have H := slow (backward_cont a γ) h i hi
  have hu : (i:ℝ) ≤ a := hi.trans hδ
  simpa only [backward,offset,min_eq_right hu,NNReal.coe_zero,min_eq_right (show (0:ℝ) ≤ a from a.val_nonneg),
    sub_zero,show (a:ℝ)+a-i = s from sub_sub_cancel _ _] using H

theorem window_close {a δ : ℝ≥0} (hδ : δ ≤ a) {ε : ℝ} (he : 0 < ε)
    (γ : Pinned.Path n) (h : backward a γ ∉ fast δ ε) :
    dist (window (T := (a:ℝ)+a) ((a:ℝ)+a-δ) γ) (window ((a:ℝ)+a) γ) ≤ ε+ε := by
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro i
  change dist (position (min _ i.val) γ) (position (min _ i.val) γ) ≤ _
  rw [min_eq_right i.property.2]
  rcases le_total i.val ((a:ℝ)+a-δ) with hi|hi
  · rw [min_eq_right hi,dist_self];positivity
  rw [min_eq_left hi]
  have ha := near_end a δ hδ γ h (show (a:ℝ)+a-δ ∈ Icc _ _ from
    ⟨le_rfl,sub_le_self _ δ.val_nonneg⟩)
  have hb := near_end a δ hδ γ h (show i.val ∈ Icc _ _ from ⟨hi,i.property.2⟩)
  exact (dist_triangle_right _ _ _).trans (add_le_add ha hb)

end FlagAreas.Return
