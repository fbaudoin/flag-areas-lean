module

public import FlagAreas.SimplexJacobi.Hilbert

/-! Bounded diagonal operators in the Jacobi basis. -/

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


def coord (f : Space u) (τ : Index n) := (basis u).repr f τ

theorem coord_inner (f : Space u) (τ : Index n) : coord f τ = ⟪basis u τ,f⟫ :=
  HilbertBasis.repr_apply_apply _ _ _

theorem ext (h : ∀ τ, coord f τ = coord g τ) : f = g :=
  (basis u).repr.injective (lp.ext (funext h))

@[simp] theorem coord_add (f g : Space u) (τ : Index n) :
    coord (f+g) τ = coord f τ + coord g τ := by simp [coord_inner,inner_add_right]

@[simp] theorem coord_sub (f g : Space u) (τ : Index n) :
    coord (f-g) τ = coord f τ - coord g τ := by simp [coord_inner,inner_sub_right]

@[simp] theorem coord_scale (c : ℝ) (f : Space u) (τ : Index n) :
    coord (c • f) τ = c * coord f τ := by simp [coord_inner,inner_smul_right]

@[simp] theorem coord_zero (u : Shape (n+1)) (τ : Index n) :
    coord (0 : Space u) τ = 0 := by simp [coord_inner]

theorem coord_basis (u : Shape (n+1)) (τ σ : Index n) :
    coord (basis u τ) σ = if σ = τ then 1 else 0 := by
  rw [coord_inner]
  exact orthonormal_iff_ite.mp (basis u).orthonormal _ _

theorem norm_le {C : ℝ} (hc : 0 ≤ C) (h : ∀ τ, ‖coord f τ‖ ≤ C * ‖coord g τ‖) :
    ‖f‖ ≤ C * ‖g‖ := by
  have H : ‖(basis u).repr f‖ ≤ ‖(basis u).repr (C • g)‖ := by
    refine lp.norm_mono (by norm_num) fun τ => ?_
    change ‖coord f τ‖ ≤ ‖coord (C • g) τ‖
    rw [coord_scale,norm_mul,Real.norm_of_nonneg hc]
    exact h τ
  simpa [norm_smul,Real.norm_of_nonneg hc] using H

variable {C : ℝ} {a : Index n → ℝ}

theorem diagonal_mem (f : Space u) (ha : ∀ τ, ‖a τ‖ ≤ C) :
    Memℓp (fun τ => a τ * coord f τ) 2 := by
  refine (((basis u).repr f).memℓp.norm.const_mul C).mono (fun τ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (ha τ) (norm_nonneg _)

def applyDiag (u : Shape (n+1)) (a : Index n → ℝ) (ha : ∀ τ, ‖a τ‖ ≤ C) (f : Space u) :=
  (basis u).repr.symm ⟨_,diagonal_mem f ha⟩

theorem coord_apply (f : Space u) (ha : ∀ τ, ‖a τ‖ ≤ C) (τ : Index n) :
    coord (applyDiag u a ha f) τ = a τ * coord f τ := by
  rw [coord,applyDiag,LinearIsometryEquiv.apply_symm_apply]
  rfl

def diagonalMap (u : Shape (n+1)) (a : Index n → ℝ) (ha : ∀ τ, ‖a τ‖ ≤ C) :
    Space u →L[ℝ] Space u :=
  LinearMap.mkContinuous
    { toFun := applyDiag u a ha
      map_add' := fun f g => ext fun τ => by simp only [coord_apply,coord_add,mul_add]
      map_smul' := fun c f => ext fun τ => by simp only [coord_apply,coord_scale,
        RingHom.id_apply,mul_left_comm] }
    C (fun f => norm_le ((norm_nonneg _).trans (ha 0)) fun τ => by
      change ‖coord (applyDiag u a ha f) τ‖ ≤ _
      rw [coord_apply,norm_mul]
      exact mul_le_mul_of_nonneg_right (ha τ) (norm_nonneg _))

theorem diagonal_coord (f : Space u) (ha : ∀ τ, ‖a τ‖ ≤ C) (τ : Index n) :
    coord (diagonalMap u a ha f) τ = a τ * coord f τ := coord_apply f ha τ

end FlagAreas.SimplexJacobi
