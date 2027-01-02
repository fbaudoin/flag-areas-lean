module

public import FlagAreas.Unitary.Horizontal
public import FlagAreas.Unitary.Volume
public import FlagAreas.Bundle.Integral

/-! Green formula for the horizontal trace and horizontal Brownian motion. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold

@[expose] public noncomputable section

namespace FlagAreas.Unitary

variable {n : ℕ} {A B : Mat n} {U V : Frame n}
open Atlas (straighten patch straighten_skew straighten_smooth straighten_deriv
  patch_apply straighten_zero inverse_smooth inverse_zero origin_target origin)

variable {x : Lie n}

local notation "I" => 𝓘(ℝ, Lie n)
local notation "J" => 𝓘(ℝ, Mat n)
local notation "K" => 𝓘(ℝ, Atlas.Space n)
attribute [local instance high] Riemann.matrixTopology


open _root_.Bundle MeasureTheory
open scoped NNReal
attribute [local instance] tanNormable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Frame n}

def horizontalEnergy (f g : Frame n → ℂ) (U : Frame n) :=
  ∑ i, ∑ j, deriv (f ∘ exponential U (generator i j)) 0 *
    deriv (g ∘ exponential U (generator i j)) 0

theorem horizontal_energy {F G : Mat n → ℂ} (h : ContDiff ℝ 2 F) (k : ContDiff ℝ 2 G)
    (U : Frame n) :
    horizontalEnergy (F ∘ matrix) (G ∘ matrix) U = Normal.pairing horizontalDir F G U := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change deriv (fun s => F (flow U (horizontalDir i j) s)) 0 *
    deriv (fun s => G (flow U (horizontalDir i j) s)) 0 = _
  rw [deriv_flow_test U _ 0 (h.differentiable (by norm_num)),
    deriv_flow_test U _ 0 (k.differentiable (by norm_num)),flow_zero]

theorem horizontal_green {f g : Frame n → ℂ} (h : ContMDiff I 𝓘(ℝ, ℂ) 2 f)
    (k : ContMDiff I 𝓘(ℝ, ℂ) 2 g) :
    (∫ U, f U * horizontalLap g U ∂Normal.haar n) =
      -(∫ U, horizontalEnergy f g U ∂Normal.haar n) := by
  obtain ⟨F,hF,hf⟩ := extend h
  obtain ⟨G,hG,hg⟩ := extend k
  rw [show f = F ∘ matrix from funext fun U => (hf U).symm,
    show g = G ∘ matrix from funext fun U => (hg U).symm]
  have e (U : Frame n) : horizontalLap (G ∘ matrix) U = Normal.lap horizontalDir G U := by
    rw [Normal.lap,← horizontal_matrix]
    ring
  simp_rw [e,horizontal_energy hF hG]
  exact Normal.green horizontalDir horizontalDir_skew hF hG

theorem horizontal_hausdorff {f g : Frame n → ℂ} (h : ContMDiff I 𝓘(ℝ, ℂ) 2 f)
    (k : ContMDiff I 𝓘(ℝ, ℂ) 2 g) :
    (∫ U, f U * horizontalLap g U ∂hausdorff n) =
      -(∫ U, horizontalEnergy f g U ∂hausdorff n) := by
  rw [hausdorff_eq,integral_smul_measure,integral_smul_measure,horizontal_green h k,smul_neg]

theorem HorizontalProblem.connection [IsProbabilityMeasure P]
    (h : HorizontalProblem P ℱ X) (p : ContinuousFrame P ℱ X)
    {t : ℝ} (ht : 0 ≤ t) (M : Area.Mesh t) (a : ℝ) (j : Fin n) :
    TendstoInMeasure P (Area.meshSum (FlagAreas.Bundle.step a j) X M) atTop (fun _ => 0) :=
  FlagAreas.Bundle.horizontal_integral p (horizontal_iff.mp h) ht M a j

open Construction

theorem horizontal_brownian [NeZero n] (V : Frame n) :
    ∃ (R : ProbabilityMeasure (Sample n)) (Y : ℝ → Sample n → Frame n),
      ContinuousFrame (R : Measure (Sample n)) (history (R : Measure (Sample n))) Y ∧
      (∀ᵐ z ∂(R : Measure (Sample n)), Y 0 z = V) ∧
      HorizontalProblem (R : Measure (Sample n)) (history (R : Measure (Sample n))) Y ∧
      Normal.Diffusion (R : Measure (Sample n)) (history (R : Measure (Sample n))) (projection Y) := by
  obtain ⟨R,Y,p,h0,h,_⟩ := matrix_solution_continuous V horizontalDir_skew
  have H := horizontal_iff.mpr h
  exact ⟨R,Y,p,h0,H,H.project p⟩

end FlagAreas.Unitary
