module

public import FlagAreas.JacobiProcess.Radial
public import FlagAreas.Skeleton.Grid

/-! The compact simplex as a state space for the Jacobi transition kernels. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}


open FlagAreas.Construction
open scoped NNReal
abbrev Point (n : ℕ) := {y : Coord (n+1) // Simplex y}
instance point_compact (n : ℕ) : CompactSpace (Point n) := isCompact_iff_compactSpace.mp compact_simplex

open Classical in
def fixPoint (z : Point n) (x : Coord (n+1)) : Point n :=
  if h : Simplex x then ⟨x,h⟩ else z

theorem fix_meas (z : Point n) : Measurable (fixPoint z) := by
  classical
  apply Measurable.subtype_mk
  have he : (fun x => (fixPoint z x).val) =
      Set.piecewise {x : Coord (n+1) | Simplex x} id (fun _ => z.val) := by
    funext x
    by_cases h : Simplex x <;> simp [fixPoint,h]
  change Measurable (fun x => (fixPoint z x).val)
  rw [he]
  exact Measurable.piecewise simplex_meas measurable_id measurable_const

theorem fix_ae (u : Shape (n+1)) (z w : Point n) (t : ℝ) :
    ∀ᵐ y ∂transition u t w.val, (fixPoint z y).val = y := by
  filter_upwards [support u w.property t] with y hy
  simp [fixPoint,hy]

def kernel (u : Shape (n+1)) (z : Point n) (t : ℝ) : Kernel (Point n) (Point n) where
  toFun w := (transition u t w.val).map (fixPoint z)
  measurable' := (Measure.measurable_map _ (fix_meas z)).comp
    ((transition_meas u t).comp measurable_subtypeVal)

instance kernel_markov (u : Shape (n+1)) (z : Point n) (t : ℝ) :
    IsMarkovKernel (kernel u z t) where
  isProbabilityMeasure w :=
    (Measure.isProbabilityMeasure_map_iff (fix_meas z).aemeasurable).mpr (probability u t w.val)

theorem mode (u : Shape (n+1)) (z : Point n) (τ : Index n) :
    Skeleton.Mode (kernel u z) (fun w => SimplexJacobi.raw u τ w.val)
      (SimplexJacobi.loss u (degree τ)) := by
  have hc : Continuous (fun w : Point n => SimplexJacobi.raw u τ w.val) := (SimplexJacobi.raw_cont u τ).comp continuous_subtypeVal
  refine ⟨hc,fun t ht w => ?_⟩
  change (∫ y, SimplexJacobi.raw u τ y.val ∂(transition u t w.val).map (fixPoint z)) = _
  rw [integral_map (fix_meas z).aemeasurable hc.aestronglyMeasurable,mul_comm,
    ← diagonal u w.property ht τ]
  apply integral_congr_ae
  filter_upwards [fix_ae u z w t] with y hy
  exact congrArg (SimplexJacobi.raw u τ) hy

end FlagAreas.JacobiProcess
