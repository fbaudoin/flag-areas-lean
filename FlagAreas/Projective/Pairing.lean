module

public import FlagAreas.Projective.Kahler

/-! Pullback of the full Hermitian pairing, including its imaginary part. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Projective

variable {n : ℕ} {r : Fin n} {U : Frame n} {A B D V W : Mat n}
open FlagAreas.Bundle (differential base)


theorem pairing_eq (r : Fin n) (Z : Mat n) (hv : ∀ j, V r j = 0) (j : Fin n) :
    pairing r Z V j = (Zᴴ * V) j j := by
  unfold pairing
  have H := Finset.sum_erase_add Finset.univ (fun i => conj (Z i j) * V i j) (Finset.mem_univ r)
  rw [hv,mul_zero,add_zero] at H
  exact H

theorem denom_inv (h : InChart U r) (j : Fin n) :
    (↑(denom r (chart U r) j) : ℂ)⁻¹ = conj (U r j) * U r j := by
  rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
    ← show weights U r j = ‖U r j‖^2 from rfl,weight_radius _ _ h,one_div,Complex.ofReal_inv]
  rfl

theorem body_diag (h : InChart U r) (hv : ∀ j, V r j = 0) (j : Fin n) :
    body U r V j j = pairing r (chart U r) V j / ↑(denom r (chart U r) j) := by
  rw [body_eq h,pairing_eq _ _ hv,div_eq_mul_inv,denom_inv h]
  ring

theorem body_pair (h : InChart U r) (V : Mat n) (hw : ∀ j, W r j = 0) (j : Fin n) :
    ((body U r V)ᴴ * body U r W) j j = pairing r V W j / ↑(denom r (chart U r) j) := by
  have E : (U : Mat n) * (U : Mat n)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  rw [body,body,conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc,
    ← mul_assoc (U : Mat n),E,one_mul,conjTranspose_mul,diagonal_conjTranspose,
    mul_assoc,diagonal_mul,← mul_assoc,mul_diagonal,pairing_eq _ _ hw,div_eq_mul_inv,denom_inv h]
  change conj (U r j) * _ = _
  ring

theorem lift_pair (U : Frame n) (r : Fin n) (V W : Mat n) (j : Fin n) :
    ((lift U r V)ᴴ * lift U r W) j j =
    ((body U r V)ᴴ * body U r W) j j - conj (body U r V j j) * body U r W j j := by
  rw [lift,lift,conjTranspose_sub,diagonal_conjTranspose,sub_mul,mul_sub,mul_sub]
  simp [diagonal_mul,mul_diagonal]

theorem hermitian_lift (h : InChart U r) (hv : ∀ j, V r j = 0) (hw : ∀ j, W r j = 0)
    (j : Fin n) :
    hermitian r (chart U r) V W j = ((lift U r V)ᴴ * lift U r W) j j := by
  rw [hermitian,lift_pair,body_pair h V hw,body_diag h hv,body_diag h hw,map_div₀,Complex.conj_ofReal]
  ring

end FlagAreas.Projective
