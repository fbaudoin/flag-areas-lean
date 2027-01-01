module

public import FlagAreas.Lamperti.Tail

/-! Compact-time integrable envelopes for powers of the radius. -/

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

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Row n} {U : Set Ω} {V : Set Γ}
    {L : Form n} {i j : ℕ}

def radialFiltration (hm : ∀ t, Measurable (B t)) : Filtration ℝ≥0 k where
  seq := past B
  mono' := past_mono B
  le' := past_le hm

def normalized (B : ℝ≥0 → Γ → ℝ) (r a : ℝ) (d : ℕ) (s : ℝ) (y : Γ) :=
  exp (-(rate a d * s)) * radius B r a s y ^ d

omit [IsProbabilityMeasure Q] in
theorem normalized_fair (h : Driver Q B) (r a : ℝ) (d : ℕ) :
    Construction.Fair Q (radialFiltration h.obs) (normalized B r a d) := by
  constructor
  · intro s
    have H := past_obs B s
    let _ := past B s
    unfold normalized radius
    simp only [Real.toNNReal_coe]
    exact (measurable_const.mul
      ((continuous_exp.measurable.comp
        ((measurable_const.add H).add measurable_const)).pow_const d)).stronglyMeasurable
  · intro s
    exact (radius_int h r a d s).const_mul _
  intro s t hst A ha
  have ha' : MeasurableSet[past B (s:ℝ).toNNReal] A := by rw [Real.toNNReal_coe];exact ha
  simp only [normalized,integral_const_mul,
    conditional_radius h r a d s.val_nonneg (show (s:ℝ) ≤ t from hst) ha']
  rw [← mul_assoc,← exp_add]
  ring_nf
  rfl

theorem radial_envelope (h : Driver Q B) (r : ℝ) (ha : 0 < a) (d : ℕ)
    {T : ℝ} (ht : 0 ≤ T) :
    ∃ D, Integrable D Q ∧ ∀ᵐ y ∂Q, ∀ s ∈ Icc 0 T, radius B r a s y ^ d ≤ D y := by
  have : Nonempty (Icc (0:ℝ) T) := ⟨⟨0,le_rfl,ht⟩⟩
  let e := TopologicalSpace.denseSeq (Icc (0:ℝ) T)
  let u (j : ℕ) : ℝ≥0 := ⟨e j,(e j).2.1⟩
  let M := normalized B r a (d*2)
  let C := exp (rate a (d*2) * T)
  have he : ∀ᵐ y ∂Q, 0 ≤ M T y := .of_forall fun _ =>
    mul_nonneg (exp_pos _).le (pow_nonneg (exp_pos _).le _)
  obtain ⟨D,hD,H⟩ := maximal_envelope (normalized_fair h r a (d*2)).martingale
    ⟨T,ht⟩ he u (fun j => (e j).2.2) (C := C) (exp_pos _)
  refine ⟨D,hD,?_⟩
  filter_upwards [H] with y hy s hs
  have hb (j : ℕ) : radius B r a (e j) y ^ d ≤ D y := by
    refine le_trans (Real.le_sqrt_of_sq_le ?_) (hy j)
    change _ ≤ C * M (e j) y
    rw [← pow_mul]
    unfold C M normalized
    rw [← mul_assoc,← exp_add]
    refine le_mul_of_one_le_left (pow_nonneg (exp_pos _).le _) (Real.one_le_exp_iff.mpr ?_)
    have hr : 0 ≤ rate a (d*2) := by unfold rate;positivity
    linarith [mul_le_mul_of_nonneg_left (e j).2.2 hr]
  have hc : Continuous (fun t : Icc (0:ℝ) T => radius B r a t y ^ d) :=
    ((h.radius_cont _ _ y).comp continuous_subtypeVal).pow d
  exact isClosed_le hc (continuous_const (y := D y)) |>.closure_subset_iff.mpr
    (show range e ⊆ _ by rintro _ ⟨j,rfl⟩;exact hb j)
    (TopologicalSpace.denseRange_denseSeq (Icc (0:ℝ) T) ⟨s,hs⟩)

end FlagAreas.Lamperti
