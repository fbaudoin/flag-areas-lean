module

public import FlagAreas.Area.Vertical

/-! Affine velocities, drift and complex brackets for the chart in §3.
The pivot row is kept as a constant row of ones. -/

open Filter Topology Matrix Complex
open scoped Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ}

theorem Jet.ratio {f g : ℝ → ℂ} {x y v b w c : ℂ}
    (h : Jet f x v w) (k : Jet g y b c) (hy : y ≠ 0) :
    Jet (fun s => f s / g s) (x/y) ((v - x/y*b)/y)
      ((w - x/y*c)/y - 2*((v - x/y*b)/y)*b/y) := by
  have hn : g 0 ≠ 0 := by rwa [k.value]
  have H := (h.regular.and k.regular).and (k.velocity.continuousAt.eventually_ne hn)
  refine ⟨by rw [h.value, k.value], H.mono fun t ht => ht.1.1.div ht.1.2 ht.2, ?_, ?_⟩
  · convert h.velocity.div k.velocity hn using 1
    rw [h.value, k.value]
    field_simp
  · have hd := ((h.acceleration.mul k.velocity).sub (h.velocity.mul k.acceleration)).div
      (k.velocity.pow 2) (pow_ne_zero _ hn)
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, h.value, k.value, h.velocity.deriv,
      k.velocity.deriv] at hd
    convert hd.congr_of_eventuallyEq (f₁ := deriv (fun s => f s / g s))
      (H.mono fun t ht => (ht.1.1.hasDerivAt.div ht.1.2.hasDerivAt ht.2).deriv) using 1
    field_simp
    ring

variable (U : Frame n) (r : Fin n)

def projected (k j : Fin n) : Row n := fun i =>
  (U k i - chart U r k j * U r i) / U r j

def affineNoise (k j i l : Fin n) := noise (projected U r k j) j i l

def affineAccel (k j i l : Fin n) :=
  entry (projected U r k j) j ((direction i l)^2) -
  2 * affineNoise U r k j i l * noise (U r) j i l / U r j

theorem projected_entry (k j : Fin n) (H : Mat n) :
    entry (projected U r k j) j H =
      (entry (U k) j H - chart U r k j * entry (U r) j H) / U r j := by
  simp only [entry, LinearMap.coe_mk, AddHom.coe_mk, projected, div_mul_eq_mul_div,
    sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]

theorem affine_jet (h : InChart U r) (k j i l : Fin n) :
    Jet (fun t => flow U (direction i l) t k j / flow U (direction i l) t r j)
      (chart U r k j) (affineNoise U r k j i l) (affineAccel U r k j i l) := by
  unfold affineAccel affineNoise noise
  rw [projected_entry, projected_entry]
  exact (entry_flow U _ k j).ratio (entry_flow U _ r j) (h j)

theorem projected_eq (h : InChart U r) (k j l : Fin n) :
    projected U r k j l = (chart U r k l - chart U r k j) * U r l / U r j := by
  rw [projected, sub_mul, show chart U r k l * U r l = U k l from div_mul_cancel₀ _ (h l)]

theorem affine_drift (h : InChart U r) (k j : Fin n) :
    ∑ i, ∑ l, affineAccel U r k j i l = 0 := by
  have hz : projected U r k j j = 0 := by simp [projected_eq U r h]
  simp only [affineAccel, Finset.sum_sub_distrib, ← map_sum, sum_direction_sq,
    map_smul, entry_one, hz, smul_zero, ← Finset.sum_div, mul_assoc, ← Finset.mul_sum,
    affineNoise, noise_mul, zero_mul, mul_zero, zero_div, sub_zero]

theorem affine_mul (h : InChart U r) (k m j l : Fin n) :
    ∑ i, ∑ s, affineNoise U r k j i s * affineNoise U r m l i s =
      -2 * ((chart U r k l - chart U r k j) * (chart U r m j - chart U r m l)) := by
  unfold affineNoise
  rw [noise_mul, projected_eq U r h, projected_eq U r h]
  have hj := h j
  have hl := h l
  field_simp

theorem row_pair (k m : Fin n) :
    ∑ i, U k i * conj (U m i) = if k = m then 1 else 0 := by
  have H := congrArg (fun M : Mat n => M k m) (Matrix.mem_unitaryGroup_iff.mp U.property)
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Matrix.one_apply] using H

theorem projected_pair (h : InChart U r) {k m : Fin n} (hk : k ≠ r) (hm : m ≠ r)
    (j : Fin n) :
    ∑ i, projected U r k j i * conj (projected U r m j i) =
      (1 + ↑(radiusSq U r j)) * ((if k = m then 1 else 0) +
        chart U r k j * conj (chart U r m j)) := by
  have he : U r j * conj (U r j) = (↑(1 / (1 + radiusSq U r j) : ℝ) : ℂ) := by
    rw [← weight_radius U r h j]
    exact (mass_cast (U r) j).symm
  simp only [projected, map_div₀, map_sub, map_mul, div_mul_div_comm, ← Finset.sum_div]
  rw [he]
  simp only [
    ofReal_inv, ofReal_one, ofReal_add, one_div, div_inv_eq_mul]
  simp only [sub_mul, mul_sub, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
    mul_left_comm (U k _) (conj _), mul_left_comm (U r _) (conj _), row_pair,
    hk, Ne.symm hm, ite_false, ite_true]
  ring


theorem affine_mul_conj (h : InChart U r) {k m : Fin n} (hk : k ≠ r) (hm : m ≠ r)
    (j l : Fin n) :
    ∑ i, ∑ s, affineNoise U r k j i s * conj (affineNoise U r m l i s) =
      if j = l then 2 * ((1 + ↑(radiusSq U r j)) * ((if k = m then 1 else 0) +
        chart U r k j * conj (chart U r m j))) else 0 := by
  unfold affineNoise
  rw [noise_mul_conj]
  by_cases he : j = l
  · subst l; rw [projected_pair U r h hk hm]
  · simp [he]

theorem affine_conj_mul_conj (h : InChart U r) (k m j l : Fin n) :
    ∑ i, ∑ s, conj (affineNoise U r k j i s) * conj (affineNoise U r m l i s) =
      -2 * ((conj (chart U r k l) - conj (chart U r k j)) *
        (conj (chart U r m j) - conj (chart U r m l))) := by
  simpa [show conj (2 : ℂ) = 2 by rw [one_add_one_eq_two.symm, map_add, map_one]] using congrArg (conj : ℂ → ℂ) (affine_mul U r h k m j l)

theorem affine_pivot (h : InChart U r) (j i s : Fin n) :
    affineNoise U r r j i s = 0 := by
  rw [affineNoise, noise, projected_entry, pivot U r h, one_mul, sub_self, zero_div]

end FlagAreas.Geometry
