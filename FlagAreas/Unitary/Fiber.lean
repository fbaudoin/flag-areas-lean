module

public import FlagAreas.Unitary.Geodesic
public import FlagAreas.Unitary.Submersion
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! The fibers of the unitary projection are totally geodesic. -/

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
attribute [local instance high] Riemann.matrixTopology

variable {γ : ℝ → Frame n} {t : ℝ}


theorem diagonal_flag (d : Fin n → ℂ) (h : (V : Mat n) = (U : Mat n) * Matrix.diagonal d) :
    flag V = flag U := by
  have E (i j : Fin n) : V i j = U i j * d j := by rw [h,Matrix.mul_diagonal]
  symm
  apply (flag_eq_iff U V).mpr
  refine ⟨d,fun j => ?_,E⟩
  have G := column_norm V j
  simp_rw [E,norm_mul,mul_pow] at G
  rw [← Finset.sum_mul,column_norm,one_mul] at G
  nlinarith [norm_nonneg (d j)]

theorem flow_flag (h : Diagonal A) (he : (V : Mat n) = flow U A t) : flag V = flag U := by
  let d : Fin n → ℂ := fun i => (t • A) i i
  have H : t • A = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [diagonal_apply_eq]
    · simp [diagonal_apply_ne _ hij,h hij]
  rw [flow,H,Matrix.exp_diagonal] at he
  exact diagonal_flag _ he

theorem totally_geodesic (h : Geodesic γ) (v : Tangent (γ 0))
    (hv : deriv (matrix ∘ γ) 0 = velocity (γ 0) v) (hp : projectT (γ 0) v = 0)
    (t : ℝ) : flag (γ t) = flag (γ 0) := by
  apply flow_flag _ (h.solution t)
  have hu : (γ 0 : Mat n)ᴴ * (γ 0 : Mat n) = 1 := (γ 0).property.1
  rw [rate,hv,velocity_eq,← mul_assoc,hu,one_mul]
  exact (kernel _ _).mp hp


theorem geodesic_initial (U : Frame n) (v : Tangent U) :
    ∃! γ : ℝ → Frame n, Geodesic γ ∧ γ 0 = U ∧
      deriv (matrix ∘ γ) 0 = velocity U v := by
  refine ⟨exponential U (body U v),⟨geodesic_exp _ _,exponential_zero _ _,?_⟩,?_⟩
  · simp only [exponential_deriv,flow_zero,velocity_eq]
  · rintro γ ⟨h,h0,hv⟩
    funext t
    apply Subtype.ext
    have hu : (U : Mat n)ᴴ * U = 1 := U.property.1
    rw [h.solution t,rate,hv,h0,velocity_eq,← mul_assoc,hu,one_mul]
    rfl

end FlagAreas.Unitary
