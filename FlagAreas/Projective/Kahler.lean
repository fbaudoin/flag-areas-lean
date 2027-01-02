module

public import FlagAreas.Projective.Tangent

/-! The exterior derivative of the area form in an affine chart. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Projective

variable {n : ℕ} {r : Fin n} {U : Frame n} {A B D V W : Mat n}
open FlagAreas.Bundle (differential base)


def pairing (r : Fin n) (Z V : Mat n) (j : Fin n) :=
  ∑ i ∈ Finset.univ.erase r, conj (Z i j) * V i j

def denom (r : Fin n) (Z : Mat n) (j : Fin n) :=
  1 + ∑ i ∈ Finset.univ.erase r, ‖Z i j‖ ^ 2

def hermitian (r : Fin n) (Z V W : Mat n) (j : Fin n) : ℂ :=
  pairing r V W j / (denom r Z j : ℂ) -
    conj (pairing r Z V j) * pairing r Z W j / (denom r Z j : ℂ)^2

def omega (r : Fin n) (Z V W : Mat n) (j : Fin n) :=
  (hermitian r Z V W j).im

theorem denom_pos (r : Fin n) (Z : Mat n) (j : Fin n) : 0 < denom r Z j := by
  unfold denom;positivity

theorem pairing_conj (r : Fin n) (Z V : Mat n) (j : Fin n) :
    conj (pairing r Z V j) = pairing r V Z j := by
  simp [pairing,mul_comm]

theorem pairing_shift (r : Fin n) (Z V W : Mat n) (j : Fin n) (s : ℝ) :
    pairing r (Z + s • V) W j = pairing r Z W j + s * pairing r V W j := by
  simp [pairing,mul_sub,Finset.mul_sum,add_mul,mul_assoc,Finset.sum_add_distrib]

theorem denom_eq (r : Fin n) (Z : Mat n) (j : Fin n) :
    denom r Z j = 1 + (pairing r Z Z j).re := by
  simp [pairing,denom,Complex.re_sum,← Complex.normSq_eq_conj_mul_self,← Complex.normSq_eq_norm_sq]

theorem denom_shift (r : Fin n) (Z V : Mat n) (j : Fin n) (s : ℝ) :
    denom r (Z + s • V) j =
      denom r Z j + 2*s*(pairing r Z V j).re + s^2*(pairing r V V j).re := by
  have H (W : Mat n) : pairing r W (Z + s • V) j =
      pairing r W Z j + s * pairing r W V j := by
    rw [← pairing_conj,pairing_shift]
    simp [pairing_conj]
  rw [denom_eq,denom_eq,pairing_shift,H,H,← pairing_conj r Z V]
  simp
  ring

theorem denom_deriv (r : Fin n) (Z V : Mat n) (j : Fin n) :
    HasDerivAt (fun s : ℝ => denom r (Z + s • V) j)
      (2*(pairing r Z V j).re) 0 := by
  simp_rw [denom_shift]
  simpa [Pi.add_def] using! ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (pairing r Z V j).re).const_add
    (denom r Z j) |>.add (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (pairing r V V j).re))

theorem base_deriv (r : Fin n) (Z V W : Mat n) (j : Fin n) :
    HasDerivAt (fun s : ℝ => base r (Z + s • V) W j)
      (((pairing r V W j).im * denom r Z j -
        (pairing r Z W j).im * (2*(pairing r Z V j).re)) / denom r Z j ^ 2) 0 := by
  have H : HasDerivAt (fun s : ℝ => (pairing r (Z + s • V) W j).im)
      (pairing r V W j).im 0 := by
    simp_rw [pairing_shift,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero]
    simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (pairing r V W j).im).const_add
      (pairing r Z W j).im)
  simpa only [zero_smul,add_zero] using! H.div (denom_deriv r Z V j)
    (by simpa using (denom_pos r Z j).ne')

/-- Exterior derivative evaluated on constant coordinate vector fields. -/
def dAlpha (r : Fin n) (Z V W : Mat n) (j : Fin n) :=
  deriv (fun s : ℝ => base r (Z + s • V) W j) 0 -
  deriv (fun s : ℝ => base r (Z + s • W) V j) 0

theorem curvature (r : Fin n) (Z V W : Mat n) (j : Fin n) :
    dAlpha r Z V W j = 2 * omega r Z V W j := by
  rw [dAlpha,(base_deriv r Z V W j).deriv,(base_deriv r Z W V j).deriv,← pairing_conj r V W,
    omega,hermitian,← Complex.ofReal_pow]
  simp only [Complex.sub_im,Complex.div_ofReal_im,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  have H := (denom_pos r Z j).ne'
  field_simp
  ring

theorem hermitian_diag (r : Fin n) (Z V : Mat n) (j : Fin n) :
    hermitian r Z V V j = ↑(fs r (fun i => Z i j) (fun i => V i j)) := by
  have h : pairing r V V j = ↑(∑ i ∈ Finset.univ.erase r, ‖V i j‖^2) := by
    simp only [pairing,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,Complex.ofReal_sum]
  change hermitian r Z V V j = Complex.ofReal (1 / denom r Z j * (∑ i ∈ Finset.univ.erase r, ‖V i j‖^2) -
    ‖(↑(1 / denom r Z j) : ℂ) * pairing r Z V j‖ ^ 2)
  rw [hermitian,h,← Complex.normSq_eq_norm_sq,Complex.ofReal_sub,Complex.normSq_eq_conj_mul_self]
  simp only [map_mul,map_div₀,map_one,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one]
  ring
end FlagAreas.Projective
