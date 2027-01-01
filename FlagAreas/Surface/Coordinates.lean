module

public import FlagAreas.Surface.Rotations

/-! Polar coordinates relative to a prescribed initial phase. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Surface

variable {n : ℕ} {u : Coord n} {μ : Measure (Coord n)}

open UnitAddTorus Period Loop
open scoped Pointwise

open Pinned

variable {z : Row n}

def polar (z w : Row n) : Point n := (masses w,wrap (step z w))

def vector (z : Row n) (p : Point n) : Row n := fun i =>
  (↑(√(p.1 i) / ‖z i‖) : ℂ) * phase p.2 i * z i

theorem polar_meas (z : Row n) : Measurable (polar z) :=
  (show Measurable (masses (n := n)) by unfold masses;fun_prop).prodMk
    ((wrap_cont n).measurable.comp (step_meas z))

theorem vector_cont (z : Row n) : Continuous (vector z) := by
  unfold vector phase
  fun_prop

theorem vector_wrap (z : Row n) (x v : Coord n) :
    vector z (x,wrap v) = restore z (x,v) := by
  funext i
  simp only [vector,restore,phase_wrap]

theorem vector_polar (hz : ∀ i, z i ≠ 0) (w : Row n) : vector z (polar z w) = w :=
  (vector_wrap _ _ _).trans (restore_step hz w)

theorem vector_inj (hz : ∀ i, z i ≠ 0) {x : Coord n} (hx : inside x)
    {v w : Torus n} (he : vector z (x,v) = vector z (x,w)) : v = w := by
  funext i
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  have hp := div_pos (sqrt_pos_of_pos (hx.1 i)) (norm_pos_iff.mpr (hz i))
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')
    (mul_right_cancel₀ (hz i) (congrFun he i))

theorem vector_masses (hz : ∀ i, z i ≠ 0) (p : Point n) (hx : inside p.1) :
    masses (vector z p) = p.1 := by
  funext i
  rw [masses,vector,norm_mul,norm_mul,phase_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (sqrt_nonneg _) (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hz i)),Real.sq_sqrt (hx.1 i).le]

theorem polar_vector (hz : ∀ i, z i ≠ 0) (p : Point n) (hx : inside p.1) :
    polar z (vector z p) = p := by
  rw [polar,vector_masses hz p hx]
  refine Prod.ext rfl (vector_inj hz hx ?_)
  have H := vector_polar hz (vector z p)
  rwa [polar,vector_masses hz p hx] at H

def coord (z : Row n) (x : Sphere n) := polar z (row x.val)

theorem coord_meas (z : Row n) : Measurable (coord z) :=
  (polar_meas z).comp (row_cont.measurable.comp measurable_subtypeVal)

theorem coord_act (hz : ∀ i, z i ≠ 0) (v : Torus n) (x : Sphere n) (hx : inside (squared x)) :
    coord z (act (rotation v) x) = (squared x,v + (coord z x).2) := by
  have he : row (act (rotation v) x).val = vector z (squared x,v + (coord z x).2) := by
    funext i
    change phase v i * row x.val i = _
    have H := congrFun (vector_polar hz (row x.val)) i
    change (↑(√(squared x i) / ‖z i‖) : ℂ) * phase (coord z x).2 i * z i = _ at H
    rw [← H,vector,phase_add]
    ring
  rw [coord,he,polar_vector hz _ hx]

end FlagAreas.Surface
