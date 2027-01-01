module

public import FlagAreas.Normal.Stationary
public import FlagAreas.Surface.Rotations

/-! Rotating a Euclidean sphere point by right multiplication by a unitary matrix. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

open Surface

def right (V : Frame n) (x : E n) : E n := WithLp.toLp 2 (row x ᵥ* (V : Mat n))

theorem right_mul (U V : Frame n) (x : E n) : right V (right U x) = right (U*V) x := by
  change WithLp.toLp 2 ((row x ᵥ* (U : Mat n)) ᵥ* (V : Mat n)) = _
  rw [vecMul_vecMul]
  rfl

theorem right_one (x : E n) : right 1 x = x := by
  change WithLp.toLp 2 (row x ᵥ* (1 : Mat n)) = _
  rw [vecMul_one]
  rfl

theorem dot_norm (x : E n) : row x ⬝ᵥ star (row x) = (‖x‖^2 : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => (mass_cast (row x) i).symm

def rightIso (V : Frame n) : E n ≃ₗᵢ[ℝ] E n where
  toFun := right V
  invFun := right V⁻¹
  left_inv x := by rw [right_mul,mul_inv_cancel,right_one]
  right_inv x := by rw [right_mul,inv_mul_cancel,right_one]
  map_add' x y := by
    change WithLp.toLp 2 ((row x + row y) ᵥ* (V : Mat n)) = _
    rw [add_vecMul]
    rfl
  map_smul' c x := by
    change WithLp.toLp 2 ((c • row x) ᵥ* (V : Mat n)) = _
    rw [smul_vecMul]
    rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective ?_)
    rw [← dot_norm,← dot_norm]
    change (row x ᵥ* (V : Mat n)) ⬝ᵥ star (row x ᵥ* (V : Mat n)) = _
    rw [star_vecMul,dotProduct_mulVec,vecMul_vecMul,
      show (V : Mat n) * (V : Mat n)ᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp V.property,vecMul_one]

def rotated (x : Sphere n) (V : Frame n) := squared (Surface.act (rightIso V) x)

theorem rotated_cont (n : ℕ) : Continuous (Function.uncurry (rotated (n := n))) := by
  apply continuous_pi
  intro i
  change Continuous (fun z : Sphere n × Frame n =>
    ‖∑ j, z.1.val j * z.2 j i‖ ^ 2)
  apply Continuous.pow
  apply Continuous.norm
  apply continuous_finsetSum
  intro j _
  exact ((PiLp.continuous_apply 2 _ j).comp
    (continuous_subtypeVal.comp continuous_fst)).mul
    ((continuous_subtypeVal.comp continuous_snd).matrix_elem j i)

theorem rotated_flag (x : Sphere n) (r : Fin n) :
    ∃ U : Frame n, ∀ V, rotated x V = (flag (U * V)).weights r := by
  obtain ⟨U,hU⟩ := Berger.completion r (z := row x.val) (by
    have H := mem_sphere_zero_iff_norm.mp x.property
    unfold Berger.OnSphere
    change (∑ j, ‖x.val j‖ ^ 2) = 1
    rw [← PiLp.norm_sq_eq_of_L2,H,one_pow])
  refine ⟨U,fun V => ?_⟩
  rw [flag_weights]
  funext i
  change ‖(row x.val ᵥ* (V : Mat n)) i‖ ^ 2 = ‖((U : Mat n) * V) r i‖ ^ 2
  rw [← hU]
  rfl

end FlagAreas.Normal
