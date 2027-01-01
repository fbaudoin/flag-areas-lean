module

public import FlagAreas.Berger.Directions

/-! A rank-one unitary completion for an arbitrary starting point of the sphere. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}

def OnSphere (z : Row n) := ∑ j, ‖z j‖ ^ 2 = 1

theorem sphere_norm {z : Row n} (hz : OnSphere z) : ∑ j, z j * conj (z j) = 1 := by
  simp only [← mass_cast z, ← ofReal_sum]
  exact (congrArg Complex.ofReal hz).trans ofReal_one

theorem reflect_unitary (w : Row n) (c : ℂ) (hc : c ≠ 0)
    (hw : w ⬝ᵥ star w = c + conj c) :
    1 - c⁻¹ • vecMulVec (star w) w ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  let A := vecMulVec (star w) w
  have ha : star A = A := by
    rw [Matrix.star_eq_conjTranspose,conjTranspose_vecMulVec]
    simp [A]
  have hsq : A * A = (c + conj c) • A := by
    unfold A
    rw [vecMulVec_mul_vecMulVec,hw,vecMulVec_smul]
  rw [Matrix.mem_unitaryGroup_iff]
  change (1 - c⁻¹ • A) * star (1 - c⁻¹ • A) = 1
  rw [star_sub,star_one,star_smul,ha,Complex.star_def,map_inv₀,sub_mul,mul_sub,
    mul_one,one_mul,mul_sub,mul_one,Matrix.smul_mul,Matrix.mul_smul,hsq,smul_smul,smul_smul]
  have he : c⁻¹ * ((conj c)⁻¹ * (c + conj c)) = c⁻¹ + (conj c)⁻¹ := by
    have hh : conj c ≠ 0 := by simpa
    field_simp
    ring
  rw [mul_assoc,he,add_smul]
  abel

theorem completion (r : Fin n) {z : Row n} (hz : OnSphere z) : ∃ V : Frame n, V r = z := by
  let e : Row n := fun i => if r = i then 1 else 0
  let w := e - z
  have hw : w ⬝ᵥ star w = conj (w r) + conj (conj (w r)) := by
    have he : e ⬝ᵥ star e = 1 := by simp [dotProduct,e]
    have h₁ : e ⬝ᵥ star z = conj (z r) := by simp [dotProduct,e]
    have h₂ : z ⬝ᵥ star e = z r := by simp [dotProduct,e]
    have h₃ : z ⬝ᵥ star z = 1 := sphere_norm hz
    unfold w
    rw [star_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,he,h₁,h₂,h₃]
    simp [e]
    ring
  by_cases hc : conj (w r) = 0
  · rw [hc,map_zero,add_zero] at hw
    have H : ∑ j, ‖w j‖^2 = 0 := by
      apply ofReal_injective
      simpa [dotProduct,Complex.mul_conj,Complex.normSq_eq_norm_sq] using hw
    refine ⟨1,?_⟩
    funext j
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖w i‖)).mp H j
      (Finset.mem_univ _)
    have h : w j = 0 := by simpa using he
    change (1 : Mat n) r j = _
    rw [Matrix.one_apply]
    exact sub_eq_zero.mp h
  · refine ⟨⟨_,reflect_unitary w _ hc hw⟩,?_⟩
    funext j
    change (1 - (conj (w r))⁻¹ • vecMulVec (star w) w : Mat n) r j = _
    rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
      Pi.star_apply,Complex.star_def,← mul_assoc,inv_mul_cancel₀ hc,one_mul,Matrix.one_apply]
    simp [w,e]

end FlagAreas.Berger
