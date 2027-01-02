module

public import FlagAreas.Transport.Transfer

/-! Global horizontal lift starting at the canonical representative. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Transport

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

open PathArea Construction.Dyadic

variable [NeZero n] {a : ℝ → ℕ → ℕ}
open Immersion FlagAreas.Normal

open Mixture Construction

theorem canonical (p : Diffusion P ℱ X) :
    ∃ a : ℝ → ℕ → ℕ, ContinuousFrame P ℱ (run a X) ∧
      MatrixProblem horizontalDir P ℱ (run a X) ∧
      (∀ᵐ ω ∂P, run a X 0 ω = choose (X 0 ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → projection (run a X) t ω = X t ω := by
  let L := choose (n := n) ∘ X 0
  have hm : Measurable L := (choose_meas n).comp (p.observed le_rfl)
  let μ := P.map L
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hv : ∀ᵐ V ∂μ, choose (flag V) = V :=
    (ae_map_iff hm.aemeasurable (measurableSet_eq_fun
      ((choose_meas n).comp (flag_measurable n)) measurable_id)).mpr
      (.of_forall fun x => by simp [L])
  obtain ⟨Q,U,q,hi,hq,hc⟩ := matrix_solution_continuous (1 : Frame n) horizontalDir_skew
  let R := μ.prod (Q : Measure (Sample n))
  have c := motion_cont μ q
  have b := motion_problem μ q hq hc
  have d := Normal.project c b (.inr rfl)
  have he : P.map (X 0) = R.map (projection (motion U) 0) := by
    have H : R.map (motion U 0) = μ := motion_initial hi
    change _ = R.map (flag ∘ motion U 0)
    rw [← Measure.map_map (flag_measurable n) (Normal.observed c le_rfl),H]
    unfold μ
    rw [Measure.map_map (flag_measurable n) hm]
    exact Measure.map_congr (.of_forall fun x => (flag_choose (X 0 x)).symm)
  have hu : ∀ᵐ z ∂R, choose (flag (motion U 0 z)) = motion U 0 z := by
    have H : R.map (motion U 0) = μ := motion_initial hi
    rw [← H] at hv
    exact ae_of_ae_map (Normal.observed c le_rfl).aemeasurable hv
  obtain ⟨a,hs⟩ := select c b hu
  obtain ⟨C,B⟩ := transfer p c b he hs
  refine ⟨a,C,B,?_,projection_eq p c b he (hs.mono fun _ hw => hw.2) C⟩
  have H : ∀ᵐ w ∂P.map (Affine.flags X), lift a 0 w = choose (w 0) := by
    rw [p.law d he]
    apply (ae_map_iff d.meas.aemeasurable (measurableSet_eq_fun (lift_meas a 0)
      ((choose_meas n).comp (measurable_pi_apply _)))).mpr
    filter_upwards [hu,hs] with y hi hy
    exact (hy.2 0 le_rfl).trans hi.symm
  exact ae_of_ae_map p.meas.aemeasurable H

end FlagAreas.Transport
