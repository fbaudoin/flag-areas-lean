module

public import FlagAreas.Lamperti.Physical

/-! The characteristic function of the Euclidean process on past events. -/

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

variable [IsProbabilityMeasure P] {Z : ℝ → Ω → Row n} {A : Set Ω} {L : Form n}

structure Heat (P : Measure Ω) (Z : ℝ → Ω → Row n) : Prop where
  cont : ∀ w, Continuous (fun t => Z t w)
  meas : ∀ t, Measurable (Z t)
  zero : ∀ (L : Form n) {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ {A}, MeasurableSet[known Z s] A →
    MeanZero P (gain A (fun _ => s) (fun _ => t) (flat Z L))

theorem heat [IsProbabilityMeasure Q] {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Row n}
    (hn : 2 ≤ n) (p : Round P ℱ X G z) (h : Driver Q B) (r : ℝ) :
    Heat (P.prod Q) (process B r G) :=
  ⟨process_cont hn h r G,process_meas hn h r p.meas,
    fun L _ _ hs hst _ ha => flat_zero hn p h r L hs hst ha⟩

namespace Heat

variable (h : Heat P Z)
include h

theorem int (L : Form n) (t : ℝ) : Integrable (fun w => wave L (Z t w)) P :=
  (integrable_const 1).mono' ((wave_cont L).measurable.comp (h.meas t)).aestronglyMeasurable
    (.of_forall fun _ => (wave_norm L _).le)

theorem integrated (L : Form n) (ht : 0 ≤ t) (A : Set Ω) :
    Integrable (flat Z L t) P ∧
    (∫ w in A, flat Z L t w ∂P) = (∫ w in A, wave L (Z t w) ∂P) -
      ∫ v in (0:ℝ)..t, symbol L * ∫ w in A, wave L (Z v w) ∂P := by
  let D (v : ℝ) (w : Ω) := symbol L * wave L (Z v w)
  have hd : Integrable (Function.uncurry D) ((volume.restrict (Ioc 0 t)).prod P) := by
    refine (integrable_const ‖symbol L‖).mono'
      (measurable_uncurry_of_continuous_of_measurable
        (fun w => continuous_const.mul ((wave_cont L).comp (h.cont w)))
        (fun u => measurable_const.mul ((wave_cont L).measurable.comp (h.meas u)))).aestronglyMeasurable ?_
    exact .of_forall fun w => by simp [Function.uncurry,D,wave_norm]
  have H := corrected_event (F := fun u w => wave L (Z u w)) ht (h.int L t) hd A
  simp only [D,integral_const_mul] at H
  exact ⟨corrected_int (F := fun u w => wave L (Z u w)) ht (h.int L t) hd,H⟩

theorem evolve (L : Form n) (hs : 0 ≤ s) (hst : s ≤ t)
    (ha : MeasurableSet[known Z s] A) :
    (∫ w in A, wave L (Z t w) ∂P) =
      Complex.exp (symbol L * ↑(t-s)) * ∫ w in A, wave L (Z s w) ∂P := by
  let F (u : ℝ) := ∫ w in A, wave L (Z u w) ∂P
  let D (u : ℝ) := symbol L * F u
  let J (u : ℝ) := ∫ v in (0:ℝ)..u, D v
  have hc : Continuous F := continuous_of_dominated (μ := P.restrict A) (bound := fun _ => 1)
    (F := fun u w => wave L (Z u w))
    (fun u => (h.int L u).restrict.aestronglyMeasurable)
    (fun _ => .of_forall fun _ => (wave_norm L _).le)
    (integrable_const _) (.of_forall fun w => (wave_cont L).comp (h.cont w))
  have hd : Continuous D := continuous_const.mul hc
  have he (u : ℝ) (hu : s ≤ u) : F u = J u + (F s - J s) := by
    obtain ⟨i,hi⟩ := h.integrated L (hs.trans hu) A
    obtain ⟨j,hj⟩ := h.integrated L hs A
    have H := (h.zero L hs hu ha).2
    unfold gain at H
    rw [integral_indicator (known_le h.meas _ _ ha),integral_sub i.restrict j.restrict,hi,hj] at H
    change F u - J u - (F s - J s) = 0 at H
    linear_combination H
  have hf (u : ℝ) (hu : s < u) : HasDerivAt F (D u) u := by
    have H : HasDerivAt J (D u) u := intervalIntegral.integral_hasDerivAt_right
      (hd.intervalIntegrable _ _) (hd.stronglyMeasurableAtFilter _ _) hd.continuousAt
    exact (H.add_const (F s - J s)).congr_of_eventuallyEq
      ((le_mem_nhds hu).mono fun v hv => he v hv)
  let K (u : ℝ) := Complex.exp (symbol L * ↑(t-u)) * F u
  have hk : Continuous K := (by fun_prop : Continuous (fun u : ℝ => Complex.exp (symbol L * ↑(t-u)))).mul hc
  have hk' (u : ℝ) (hu : s < u) : HasDerivAt K 0 u := by
    convert (((((hasDerivAt_id' u).const_sub t).ofReal_comp).const_mul (symbol L)).cexp).mul
      (hf u hu) using 1
    simp only [D]
    push_cast
    ring
  simpa [K,F] using zero_deriv hk.continuousOn hk' hst

end Heat

end FlagAreas.Lamperti
