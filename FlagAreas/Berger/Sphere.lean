module

public import FlagAreas.Berger.Existence
public import FlagAreas.Berger.Hessian
public import FlagAreas.Uniqueness.Event

/-! The sphere martingale problem with the Berger Laplacian. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n}
    {r : Fin n} {b : ℝ} {f : Test n}

variable {Z : ℝ → Ω → Row n}

structure Diffusion (b : ℝ) (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (Z : ℝ → Ω → Row n) :
    Prop where
  observed : ∀ s : ℝ, 0 ≤ s → Measurable[ℱ s.toNNReal] (Z s)
  paths : ∀ᵐ ω ∂P, ContinuousOn (fun s => Z s ω) (Ici 0) ∧
    ∀ s, 0 ≤ s → OnSphere (Z s ω)
  tests : ∀ f : Row n → ℂ, ContDiff ℝ 2 f → LocalTest P ℱ
    (fun s ω => f (Z s ω)) (fun s ω => generator b f (Z s ω))

theorem Model.diffusion (p : Model b P ℱ U) (r : Fin n) : Diffusion b P ℱ (rowPath U r) := by
  constructor
  · intro s hs
    have H := p.cont.entry s.toNNReal r
    rw [Real.coe_toNNReal _ hs] at H
    let _ := ℱ s.toNNReal
    exact Measurable.of_eval H
  · have hc : Continuous (fun X : Frame n => X r) :=
      (row_smooth r).continuous.comp continuous_subtypeVal
    exact p.cont.paths.mono fun ω h =>
      ⟨hc.comp_continuousOn h,fun s _ => weights_sum (U s ω) r⟩
  · intro f hf
    let G (M : Mat n) := f (M r)
    have hG : ContDiff ℝ 2 G := hf.comp (row_smooth r)
    have H := (p.test hG).1
    have he (X : Frame n) : matrixOperator (moving (basis b) X) G X =
        generator b f (X r) := row_generator b X r _ (berger_data b r X) hf.contDiffAt
    simp_rw [he] at H
    exact H

theorem sphere_compact : IsCompact {z : Row n | OnSphere z} := by
  have hc : IsClosed {z : Row n | OnSphere z} :=
    isClosed_eq (show Continuous (fun z : Row n => ∑ j, ‖z j‖ ^ 2) by fun_prop) continuous_const
  refine (isCompact_closedBall (0 : Row n) 1).of_isClosed_subset hc ?_
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have he : ‖z j‖^2 ≤ 1 := (Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hz
  nlinarith

theorem generator_cont (b : ℝ) {f : Row n → ℂ} (hf : ContDiff ℝ 2 f) :
    Continuous (generator b f) := by
  have h₁ := hf.continuous_fderiv (by norm_num)
  have h₂ := (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  unfold generator round verticalSecond euclideanTrace
  fun_prop

theorem Diffusion.meas (p : Diffusion b P ℱ Z) {s : ℝ} (hs : 0 ≤ s) :
    Measurable (Z s) := (p.observed s hs).mono (ℱ.le _) le_rfl

theorem Diffusion.bounded (p : Diffusion b P ℱ Z) {f : Row n → ℂ} (hf : ContDiff ℝ 2 f) :
    BoundedTest P (fun s ω => f (Z s ω)) (fun s ω => generator b f (Z s ω)) := by
  have hg := generator_cont b hf
  obtain ⟨C,hC⟩ := sphere_compact.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨K,hK⟩ := sphere_compact.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨fun _ hs => (hf.continuous.measurable.comp (p.meas hs)).aestronglyMeasurable,
    fun _ hs => (hg.measurable.comp (p.meas hs)).aestronglyMeasurable,
    p.paths.mono fun _ h => hg.comp_continuousOn h.1,
    max 0 (max C K),le_max_left _ _,p.paths.mono fun _ h t ht =>
      ⟨(hC _ (h.2 t ht)).trans ((le_max_left _ _).trans (le_max_right _ _)),
       (hK _ (h.2 t ht)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩


open Construction

/-- The sphere-valued process solves the extrinsic Berger martingale problem
and carries the continuous arguments and finite-time formula of §5. -/
theorem sphere_diffusion (hn : 2 ≤ n) (b : ℝ) (z : Row n)
    (hz : OnSphere z) (hne : ∀ j, z j ≠ 0) :
    ∃ (P : ProbabilityMeasure (Sample n))
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Sample n)))
      (Z : ℝ → Sample n → Row n),
      Diffusion b P ℱ Z ∧
      (∀ᵐ ω ∂(P : Measure (Sample n)), Z 0 ω = z ∧
        ContinuousOn (fun s => wind Z s ω) (Ici 0) ∧
        ∀ s, 0 ≤ s → ∀ j, Z s ω j ≠ 0 ∧
          (‖Z s ω j‖ : ℂ) * cexp (↑(Complex.arg (z j) + wind Z s ω j) * I) = Z s ω j) ∧
      Transform b P (masses z) (massPath Z) (wind Z) ∧
      Tendsto (fun t => P.map (fun ω => t⁻¹ • wind Z t ω)) atTop (𝓝 (limitLaw n)) := by
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨P,U,p,h,k,l⟩ := sphere_winding hn b i z hz hne
  exact ⟨P,_,rowPath U i,p.diffusion i,h.mono fun _ H =>
    ⟨H.1,H.2.1,fun t ht => (H.2.2 t ht).2⟩,k,l⟩

end FlagAreas.Berger
