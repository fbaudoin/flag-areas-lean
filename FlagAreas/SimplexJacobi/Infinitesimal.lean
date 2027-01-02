module

public import FlagAreas.SimplexJacobi.StrongContinuity
public import FlagAreas.SimplexJacobi.KernelL2

/-! The infinitesimal generator of the integral semigroup is exactly the Jacobi graph. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}


open scoped RealInnerProductSpace InnerProductSpace
open Submodule
variable {τ σ : Index n}

variable {f g : Space u}


def quotient (f : Space u) (t : ℝ) := t⁻¹ • (evolution u t f - f)

theorem quotient_limit (f : Space u) (τ : Index n) :
    Tendsto (fun t => coord (quotient f t) τ) (𝓝[>] 0)
      (𝓝 (-loss u (degree τ) * coord f τ)) := by
  have H := ((((hasDerivAt_id' (0:ℝ)).const_mul (-loss u (degree τ))).exp).mul_const
    (coord f τ)).tendsto_slope_zero_right
  simp only [zero_add,mul_zero,Real.exp_zero,one_mul,mul_one,smul_eq_mul] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [quotient,coord_scale,coord_sub,evolution_coord,damping,max_eq_left (le_of_lt ht)]

theorem quotient_bound (f : Space u) (τ : Index n) {t : ℝ} (ht : 0 < t) :
    ‖coord (quotient f t) τ‖ ≤ ‖-loss u (degree τ) * coord f τ‖ := by
  let a := loss u (degree τ)
  have ha : 0 ≤ a := loss_nonneg _ _
  have h : Real.exp (-a*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ht.le)
  rw [quotient,coord_scale,coord_sub,evolution_coord,damping,max_eq_left ht.le,
    ← sub_one_mul,← mul_assoc,norm_mul,norm_mul (-loss u (degree τ))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change ‖t⁻¹ * (Real.exp (-a*t) - 1)‖ ≤ ‖-a‖
  rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr h),norm_neg,Real.norm_of_nonneg ha,
    ← div_eq_inv_mul,div_le_iff₀ ht]
  linarith [Real.add_one_le_exp (-a*t)]

theorem generator_iff (f g : Space u) :
    HasDerivWithinAt (fun t => evolution u t f) g (Ici 0) 0 ↔ Graph f g := by
  rw [hasDerivWithinAt_iff_tendsto_slope,show Ici (0:ℝ) \ {0} = Ioi 0 by ext x; simp [lt_iff_le_and_ne,ne_comm]]
  have he : _root_.slope (fun t => evolution u t f) 0 = quotient f := by
    funext t
    rw [slope_def_module,sub_zero,evolution_zero,quotient]
  rw [he]
  constructor
  · intro h τ
    exact tendsto_nhds_unique (coord_tendsto h τ) (quotient_limit f τ)
  intro h
  refine dominated (fun τ => by rw [h τ];exact quotient_limit f τ) g (fun _ => le_rfl) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht τ
  rw [h τ]
  exact quotient_bound f τ ht

end FlagAreas.SimplexJacobi
