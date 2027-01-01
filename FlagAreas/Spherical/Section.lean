module

public import FlagAreas.Metric.Converse
public import FlagAreas.Mixture.Frame

/-! A measurable unitary completion of a sphere point. -/

open Filter Topology MeasureTheory Set Matrix Complex
open FlagAreas.Geometry hiding normalized
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Spherical

open Berger Construction
open scoped FlagAreas.Normal
variable {n : ℕ} {b : ℝ} {z : Row n}

def reflect (r : Fin n) (z : Row n) : Mat n :=
  let w := (fun i => if r = i then 1 else 0 : Row n) - z
  1 - (conj (w r))⁻¹ • vecMulVec (star w) w

theorem reflect_spec (r : Fin n) (hz : OnSphere z) :
    reflect r z ∈ Frame n ∧ reflect r z r = z := by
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
    change (1 - (conj (w r))⁻¹ • vecMulVec (star w) w : Mat n) ∈ Frame n ∧ _
    have heq : reflect r z = 1 := by
      change (1 - (conj (w r))⁻¹ • vecMulVec (star w) w : Mat n) = 1
      rw [hc,_root_.inv_zero,zero_smul,sub_zero]
    change reflect r z ∈ Frame n ∧ _
    rw [heq]
    refine ⟨one_mem _,?_⟩
    funext j
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖w i‖)).mp H j
      (Finset.mem_univ _)
    have h : w j = 0 := by simpa using he
    change (1 : Mat n) r j = _
    rw [Matrix.one_apply]
    exact sub_eq_zero.mp h
  · refine ⟨reflect_unitary w _ hc hw,?_⟩
    funext j
    change (1 - (conj (w r))⁻¹ • vecMulVec (star w) w : Mat n) r j = _
    rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
      Pi.star_apply,Complex.star_def,← mul_assoc,inv_mul_cancel₀ hc,one_mul,Matrix.one_apply]
    simp [w,e]

open Classical in
def sectionFrame (r : Fin n) (z : Row n) : Frame n :=
  if h : OnSphere z then flipFrame ⟨reflect r z,(reflect_spec r h).1⟩ else 1

theorem section_spec (r : Fin n) (hz : OnSphere z) :
    Metric.column r (sectionFrame r z) = z := by
  rw [sectionFrame,dite_eq_left hz]
  exact (reflect_spec r hz).2

open Classical in
theorem section_meas (r : Fin n) : Measurable (sectionFrame r) := by
  apply (Normal.entry_embedding n).measurable_comp_iff.mp
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have he (z : Row n) : sectionFrame r z i j =
      if OnSphere z then reflect r z j i else (1 : Mat n) i j := by
    unfold sectionFrame
    split <;> rfl
  change Measurable (fun z => sectionFrame r z i j)
  simp_rw [he]
  refine Measurable.ite sphere_compact.isClosed.measurableSet ?_ measurable_const
  simp only [reflect,Matrix.sub_apply,Matrix.smul_apply,vecMulVec_apply,Pi.star_apply,
    Pi.sub_apply,Complex.star_def,smul_eq_mul]
  fun_prop

end FlagAreas.Spherical
