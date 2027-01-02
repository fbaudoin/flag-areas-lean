module

public import FlagAreas.Metric.Tensor
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Sphere tangent spaces in real coordinates on complex Euclidean space. -/

open Filter Topology Set FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff Manifold RealInnerProductSpace

@[expose] public noncomputable section

namespace FlagAreas.BergerMetric

open Surface (E Sphere row)
open FlagAreas.Metric (dot)
variable {n : ℕ} [NeZero n] {b : ℝ}

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin (2*n-1))
local notation "I" => 𝓘(ℝ, Model n)
local notation "J" => 𝓘(ℝ, E n)


scoped instance dimension (n : ℕ) [NeZero n] :
    Fact (Module.finrank ℝ (E n) = 2*n-1+1) :=
  ⟨by rw [Surface.dim];have := NeZero.pos n;omega⟩

abbrev Tangent (z : Sphere n) := TangentSpace I z

def coords (n : ℕ) : E n ≃L[ℝ] Row n :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)

omit [NeZero n] in
theorem real_inner (x y : E n) : inner ℝ x y = dot (row x) (row y) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change ((y i) * conj (x i)).re = _
  simp [row,Complex.mul_re]
  ring

def velocity (z : Sphere n) : Tangent z →L[ℝ] Row n :=
  (coords n).toContinuousLinearMap.comp (mvfderiv I (fun z : Sphere n => (z : E n)) z)

theorem injective (z : Sphere n) : Function.Injective (velocity z) :=
  (coords n).injective.comp (injective_mvfderiv_subtypeVal_sphere z)

theorem tangent_iff (z : Sphere n) (v : Row n) :
    v ∈ range (velocity z) ↔ dot v (row z.val) = 0 := by
  have H := range_mvfderiv_subtypeVal (n := 2*n-1) z
  have G := SetLike.ext_iff.mp H ((coords n).symm v)
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,real_inner] at G
  have he : row ((coords n).symm v) = v := (coords n).apply_symm_apply _
  rw [he,Metric.dot_comm] at G
  rw [← G]
  exact ⟨by rintro ⟨x,rfl⟩;exact ⟨x,((coords n).symm_apply_apply _).symm⟩,
    by rintro ⟨x,hx⟩;exact ⟨x,(coords n).eq_symm_apply.mp hx⟩⟩

end FlagAreas.BergerMetric
