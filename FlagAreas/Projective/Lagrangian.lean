module

public import FlagAreas.Projective.Pairing

/-! The product symplectic orthogonal is exactly the flag tangent space. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate ComplexOrder

@[expose] public noncomputable section

namespace FlagAreas.Projective

variable {n : ℕ} {r : Fin n} {U : Frame n} {A B D V W : Mat n}
open FlagAreas.Bundle (differential base)


theorem skew_isotropic (ha : Skew A) (hb : Skew B) : (Aᴴ * B).trace.im = 0 := by
  have H := congrArg Complex.im (trace_conjTranspose (Aᴴ * B))
  rw [conjTranspose_mul,conjTranspose_conjTranspose,show Bᴴ = -B from hb,
    show Aᴴ = -A from ha,neg_mul,neg_mul,trace_neg,trace_neg,trace_mul_comm B A] at H
  simp at H
  rw [show Aᴴ = -A from ha,neg_mul,trace_neg,Complex.neg_im]
  linarith

theorem orthogonal_skew (hh : Horizontal A)
    (h : ∀ B : Mat n, Skew B → Horizontal B → (Aᴴ * B).trace.im = 0) : Skew A := by
  let S := A + Aᴴ
  have hs : Sᴴ = S := by simp [S,add_comm]
  have hi : Skew (Complex.I • S) := by
    simp [Skew,conjTranspose_smul,hs]
  have hv : Horizontal (Complex.I • S) := by
    intro j
    simp [S,show A j j = 0 from hh j]
  have H := h _ hi hv
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_im] at H
  simp only [Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add] at H
  have K : (A * S).trace = star (Aᴴ * S).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,hs,conjTranspose_conjTranspose,trace_mul_comm]
  have E : Sᴴ * S = Aᴴ * S + A * S := by
    conv_lhs => lhs;unfold S;rw [conjTranspose_add,conjTranspose_conjTranspose]
    rw [add_mul]
  have hz : S = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [E,trace_add,K]
    apply Complex.ext <;> simp [H]
  exact eq_neg_of_add_eq_zero_left (show Aᴴ + A = 0 by rw [add_comm]; exact hz)

theorem sum_omega (h : InChart U r) (hv : ∀ j, V r j = 0) (hw : ∀ j, W r j = 0) :
    ∑ j, omega r (chart U r) V W j =
      ((lift U r V)ᴴ * lift U r W).trace.im := by
  simp only [omega,hermitian_lift h hv hw,Matrix.trace,Matrix.diag_apply,Complex.im_sum]

theorem isotropic (h : InChart U r) (hv : Tangent r (chart U r) V)
    (hw : Tangent r (chart U r) W) : ∑ j, omega r (chart U r) V W j = 0 := by
  rw [sum_omega h hv.1 hw.1]
  exact skew_isotropic ((skew_iff h V).mpr hv.2) ((skew_iff h W).mpr hw.2)

theorem sum_curvature (h : InChart U r) (hv : Tangent r (chart U r) V)
    (hw : Tangent r (chart U r) W) : ∑ j, dAlpha r (chart U r) V W j = 0 := by
  simp only [curvature,← Finset.mul_sum,isotropic h hv hw,mul_zero]

theorem lagrangian (h : InChart U r) (hv : ∀ j, V r j = 0) :
    Tangent r (chart U r) V ↔
      ∀ W, Tangent r (chart U r) W → ∑ j, omega r (chart U r) V W j = 0 := by
  refine ⟨fun hV _ hW => isotropic h hV hW,fun H => ⟨hv,(skew_iff h V).mp ?_⟩⟩
  apply orthogonal_skew (horizontal _ _ _)
  intro B hb hh
  let W := differential U r (↑U * B)
  have he : lift U r W = B := left_inverse h hh
  have hw : Tangent r (chart U r) W := by
    refine ⟨fun j => ?_,(skew_iff h W).mp (by rwa [he])⟩
    simp [W,differential,pivot U r h]
  rw [← he,← sum_omega h hv hw.1]
  exact H W hw

end FlagAreas.Projective
