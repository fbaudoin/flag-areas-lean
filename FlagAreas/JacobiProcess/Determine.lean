module

public import FlagAreas.JacobiProcess.State
public import FlagAreas.Skeleton.Past

/-! Jacobi modes determine finite measures on the compact simplex. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}


open FlagAreas.Construction
open scoped NNReal
open SimplexJacobi (raw raw_cont)
variable {z : Point n} {P : Measure (Raw ℝ (Point n))} [IsProbabilityMeasure P]

theorem point_int {μ : Measure (Point n)} [IsFiniteMeasure μ] {f : Point n → ℝ}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem power_expansion (u : Shape (n+1)) (μ : Measure (Point n)) [IsFiniteMeasure μ]
    (p : Index (n+1)) :
    ∫ w, power p w.val ∂μ = ∑ τ ∈ Koornwinder.indices n (degree p),
      SimplexJacobi.component u τ (power p) / SimplexJacobi.normSq u τ * ∫ w, raw u τ w.val ∂μ := by
  let c (τ : Index n) := SimplexJacobi.component u τ (power p) / SimplexJacobi.normSq u τ
  have e (w : Point n) : power p w.val = ∑ τ ∈ Koornwinder.indices n (degree p), c τ * raw u τ w.val := by
    refine (SimplexJacobi.poly_expansion u (Poly.mon p le_rfl) w.property).symm.trans ?_
    exact Finset.sum_congr rfl fun τ _ => by unfold c;ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun τ _ => (point_int (μ := μ)
    (f := fun w => raw u τ w.val) (by fun_prop)).const_mul _)]
  simp_rw [integral_const_mul]
  rfl

theorem determine (u : Shape (n+1)) {μ ν : Measure (Point n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ τ, (∫ w, raw u τ w.val ∂μ) = ∫ w, raw u τ w.val ∂ν) : μ = ν := by
  have hm : Measurable (Subtype.val : Point n → Coord (n+1)) := measurable_subtypeVal
  have he (k : Index (n+1)) : weighted μ Subtype.val (fun _ => 1) (power k) =
      weighted ν Subtype.val (fun _ => 1) (power k) := by
    simp only [weighted,one_mul,integral_complex_ofReal,power_expansion u,h]
  have F := weighted_functional hm (P := μ) (.of_forall fun w => w.property) (integrable_const (1:ℂ))
  have G := weighted_functional hm (P := ν) (.of_forall fun w => w.property) (integrable_const (1:ℂ))
  apply (MeasurableEmbedding.subtypeVal (simplex_meas (n := n+1))).map_injective
  ext s hs
  rw [Measure.map_apply measurable_subtypeVal hs,Measure.map_apply measurable_subtypeVal hs]
  have E := F.ext_event G he hs
  rw [weighted_event hm hs,weighted_event hm hs] at E
  have H : μ.real (Subtype.val ⁻¹' s) = ν.real (Subtype.val ⁻¹' s) := by simpa using E
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp H

end FlagAreas.JacobiProcess
