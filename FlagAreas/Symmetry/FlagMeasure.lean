module

public import FlagAreas.Symmetry.RandomPhase

/-! The quotient measurable space of nested flags. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Construction
open scoped NNReal Matrix.Norms.Operator BigOperators

@[expose] public noncomputable section

namespace FlagAreas.Symmetry

variable {n : ℕ} {D : Directions n} {F : Mat n → ℂ}
open FlagAreas.Uniqueness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n}
    {s t : ℝ} {A : Set Ω}

def entries (W : Frame n) : Entries n := fun i j => W i j

/-- A set of flags is measurable exactly when its preimage on frames
is measurable in the matrix entries. -/
instance flagSigma (n : ℕ) : MeasurableSpace (FullFlag n) :=
  MeasurableSpace.map flag (MeasurableSpace.comap entries inferInstance)

theorem flag_event {E : Set (FullFlag n)} (hE : MeasurableSet E) :
    ∃ B : Set (Entries n), MeasurableSet B ∧ ∀ W : Frame n, entries W ∈ B ↔ flag W ∈ E := by
  obtain ⟨B,hB,he⟩ := hE
  exact ⟨B,hB,fun W => Set.ext_iff.mp he W⟩

theorem flag_phase (W : Frame n) (z : Torus n) : flag (W * phaseMatrix z) = flag W :=
  ((flag_eq_iff _ _).mpr ((samePhases_iff _ _).mpr ⟨z,rfl⟩)).symm

theorem flag_adapted (p : ContinuousFrame P ℱ U) (hs : 0 ≤ s) :
    Measurable[ℱ s.toNNReal] (projection U s) := by
  intro E hE
  obtain ⟨B,hB,he⟩ := flag_event hE
  have heq : projection U s ⁻¹' E = readFrame U s ⁻¹' B :=
    Set.ext fun x => (he (U s x)).symm
  rw [heq]
  exact read_adapted p hs hB

theorem flag_meas (p : ContinuousFrame P ℱ U) (hs : 0 ≤ s) :
    Measurable (projection U s) := (flag_adapted p hs).mono (ℱ.le _) le_rfl

omit m in
theorem phase_event {E : Set (FullFlag n)} {B : Set (Entries n)}
    (he : ∀ W : Frame n, entries W ∈ B ↔ flag W ∈ E) :
    readFrame (randomized U) s ⁻¹' B ∩ (univ ×ˢ A) =
      univ ×ˢ (projection U s ⁻¹' E ∩ A) := by
  ext w
  change (entries (U s w.2 * phaseMatrix w.1) ∈ B ∧ w.1 ∈ univ ∧ w.2 ∈ A) ↔
    w.1 ∈ univ ∧ flag (U s w.2) ∈ E ∧ w.2 ∈ A
  simp [he,flag_phase]

variable [IsProbabilityMeasure P]
variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {ℱ' : Filtration ℝ≥0 m'} {V : ℝ → Ω' → Frame n}
    {B : Set Ω'} {D' : Directions n}

theorem OrbitAgree.inter (h : OrbitAgree P U A Q V B s)
    (p : ContinuousFrame P ℱ U) (q : ContinuousFrame Q ℱ' V)
    (hs : 0 ≤ s) {E : Set (FullFlag n)} (he : MeasurableSet E) :
    OrbitAgree P U (projection U s ⁻¹' E ∩ A) Q V (projection V s ⁻¹' E ∩ B) s := by
  obtain ⟨C,hC,heq⟩ := flag_event he
  unfold OrbitAgree at *
  have H := h.inter (random_meas p hs) (random_meas q hs) hC
  rwa [phase_event heq,phase_event heq] at H

def orbital (F : Mat n → ℂ) (W : FullFlag n) :=
  ∫ z, F (↑((flag_surjective W).choose * phaseMatrix z)) ∂haar n

theorem orbital_flag (F : Mat n → ℂ) (W : Frame n) :
    orbital F (flag W) = ∫ z, F (↑(W * phaseMatrix z)) ∂haar n := by
  obtain ⟨w, hw⟩ := (samePhases_iff _ _).mp
    ((flag_eq_iff _ _).mp (flag_surjective (flag W)).choose_spec.symm)
  simp only [orbital, hw, mul_assoc, ← phase_mul]
  exact integral_mul_left_eq_self (fun z => F (((W * phaseMatrix z : Frame n) : Mat n))) w

theorem orbital_meas (hF : Continuous F) : Measurable (orbital F) := by
  let g (u : Entries n × Torus n) := F (Matrix.of u.1 * (phaseMatrix u.2 : Mat n))
  have hc : Continuous g := hF.comp ((continuous_matrix fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
      (continuous_subtypeVal.comp (phase_continuous.comp continuous_snd)))
  have hm := (hc.stronglyMeasurable.integral_prod_right' (ν := haar n)).measurable
  intro E he
  refine ⟨_, hm he, ?_⟩
  ext W
  exact (iff_of_eq (congrArg (fun c => c ∈ E) (orbital_flag F W))).symm

theorem orbital_integral (p : ContinuousFrame P ℱ U) (hs : 0 ≤ s)
    (hF : Continuous F) :
    (∫ w, F (randomized U s w) ∂(haar n).prod P) =
      ∫ W, orbital F W ∂P.map (projection U s) := by
  rw [integral_map (flag_meas p hs).aemeasurable (orbital_meas hF).aestronglyMeasurable,
    integral_prod_symm _ (random_int p hs hF)]
  exact integral_congr_ae (ae_of_all _ fun x => (orbital_flag F (U s x)).symm)

theorem orbit_initial (p : ContinuousFrame P ℱ U) (q : ContinuousFrame Q ℱ' V)
    (hi : P.map (projection U 0) = Q.map (projection V 0)) :
    OrbitAgree P U univ Q V univ 0 := by
  intro F hF
  rw [univ_prod_univ,univ_prod_univ,setIntegral_univ,setIntegral_univ,
    orbital_integral p le_rfl hF.continuous, orbital_integral q le_rfl hF.continuous,hi]

end FlagAreas.Symmetry
