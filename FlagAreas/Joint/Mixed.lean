module

public import FlagAreas.SkewProduct.Lift

/-! The mixed affine-coordinate and argument covariance in Section 4.2. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Joint

variable {n : ℕ}


def radius (r : Fin n) (z : AffineSpace n) (j : Fin n) :=
  ∑ k ∈ Finset.univ.erase r, ‖z (k,j)‖^2

/-- The complex mixed covariance, with the redundant pivot row set to zero. -/
def cross (r : Fin n) (z : AffineSpace n) (j : Fin n) : AffineSpace n := fun p =>
  if p.1 = r then 0 else
    if p.2 = j then -I * (1 + ↑(radius r z j)) * z p
    else I * (z (p.1,j) - z p)

variable (U : Frame n) (r : Fin n)

def angleSpeed (H : Mat n) : Coord n :=
  fun j => (entry (U r) j H / U r j).im

theorem pure_angle (h : InChart U r) (k m j : Fin n) :
    ∑ i, ∑ l, affineNoise U r k m i l * (noise (U r) j i l / U r j) =
      -2 * (chart U r k j - chart U r k m) := by
  simp only [← mul_div_assoc,← Finset.sum_div,affineNoise]
  rw [noise_mul,projected_eq U r h]
  have hm := h m
  have hj := h j
  field_simp

theorem mixed_angle (h : InChart U r) {k : Fin n} (hk : k ≠ r) (m j : Fin n) :
    ∑ i, ∑ l, affineNoise U r k m i l * conj (noise (U r) j i l / U r j) =
      if m = j then -2 * (1 + ↑(radiusSq U r j)) * chart U r k j else 0 := by
  simp only [map_div₀,← mul_div_assoc,← Finset.sum_div,affineNoise]
  rw [noise_mul_conj]
  by_cases hm : m = j
  · subst m
    have H : U r j * conj (U r j) = (↑(1 / (1 + radiusSq U r j) : ℝ) : ℂ) := by
      rw [← weight_radius U r h j]
      exact (mass_cast (U r) j).symm
    simp only [ite_true,projected,div_mul_eq_mul_div,← Finset.sum_div,← mul_div_assoc,
      div_div,H]
    simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,row_pair,hk,
      ite_false,ite_true]
    push_cast
    simp only [one_div,div_inv_eq_mul]
    ring
  · simp [hm]

theorem cross_entry (h : InChart U r) (k m j : Fin n) :
    ∑ i, ∑ l, (angleSpeed U r (direction i l) j : ℂ) * affineNoise U r k m i l =
      cross r (ratios r U) j (k,m) := by
  by_cases hk : k = r
  · subst k
    simp [affine_pivot U r h,cross]
  have E (a b : ℂ) : (a.im : ℂ) * b = (I / 2) * (b * conj a - b * a) := by
    apply Complex.ext <;> simp <;> ring
  unfold angleSpeed
  simp_rw [E,← Finset.mul_sum,Finset.sum_sub_distrib]
  have P := pure_angle U r h k m j
  have M := mixed_angle U r h hk m j
  unfold noise at P M
  rw [P,M]
  change _ = if k = r then 0 else if m = j then -I * (1 + ↑(radiusSq U r j)) * chart U r k m
    else I * (chart U r k j - chart U r k m)
  by_cases hm : m = j
  · subst m; simp [hk]; ring
  · simp [hk,hm]; ring

theorem diagonal_zero (h : InChart U r) (i : Fin n) : chartSpeed U r i i = 0 := by
  funext p
  rcases p with ⟨k,m⟩
  simp only [chartSpeed,affineNoise,noise_diagonal,Pi.zero_apply]
  by_cases he : i = m
  · subst i; simp [projected_eq U r h]
  · simp [he]

theorem cross_sum (h : InChart U r) (j : Fin n) :
    ∑ i, ∑ l, angleSpeed U r (horizontalDir i l) j • chartSpeed U r i l =
      cross r (ratios r U) j := by
  have E (i l : Fin n) : angleSpeed U r (horizontalDir i l) j • chartSpeed U r i l =
      angleSpeed U r (direction i l) j • chartSpeed U r i l := by
    by_cases he : i = l
    · subst l; rw [diagonal_zero U r h,smul_zero,smul_zero]
    · simp [horizontalDir,he]
  simp_rw [E]
  funext p
  rcases p with ⟨k,m⟩
  simp only [Finset.sum_apply,Pi.smul_apply,Complex.real_smul]
  exact cross_entry U r h k m j

end FlagAreas.Joint
