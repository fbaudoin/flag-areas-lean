module

public import FlagAreas.Geometry.Brackets
public import FlagAreas.Characteristics

/-! Polar Itô data for a complex row. The real parts of conjugate
and unconjugated products separate the radial and angular brackets. -/

open Complex
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ}

structure RowData (n : ℕ) where
  drift : Row n
  zz : Fin n → Fin n → ℂ
  zb : Fin n → Fin n → ℂ

def masses (z : Row n) : Coord n := fun j => ‖z j‖ ^ 2

theorem mass_cast (z : Row n) (j : Fin n) : (masses z j : ℂ) = z j * conj (z j) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rfl

/-- Brackets of the increments conjugate(z_j) dz_j. -/
def RowData.ordinary (c : RowData n) (z : Row n) (j k : Fin n) :=
  conj (z j) * conj (z k) * c.zz j k

def RowData.hermitian (c : RowData n) (z : Row n) (j k : Fin n) :=
  conj (z j) * z k * c.zb j k

/-- Itô formula for squared moduli and locally lifted arguments.
Angular formulas are interpreted only at nonzero coordinates. -/
def RowData.polar (c : RowData n) (z : Row n) : Characteristics n where
  radial j := 2 * (conj (z j) * c.drift j).re + (c.zb j j).re
  angle j := (conj (z j) * c.drift j).im / masses z j -
    (c.ordinary z j j).im / (2 * masses z j ^ 2)
  rr j k := 2 * ((c.hermitian z j k).re + (c.ordinary z j k).re)
  aa j k := ((c.hermitian z j k).re - (c.ordinary z j k).re) / (2 * masses z j * masses z k)
  ra j k := ((c.ordinary z j k).im - (c.hermitian z j k).im) / masses z k

def delta (j k : Fin n) : ℝ := if j = k then 1 else 0

/-- B adds twice its entries to the angular covariance. This includes
horizontal motion (zero) and the full unitary process (identity). -/
def rowModel (B : Cov n) (z : Row n) : RowData n where
  drift j := -↑((n : ℝ) - 1 + B j j) * z j
  zz j k := -2 * ↑(1 + B j k - delta j k) * (z k * z j)
  zb j k := 2 * ↑(delta j k) + 2 * ↑(B j k - delta j k) * (z j * conj (z k))

theorem model_drift (B : Cov n) (z : Row n) (j : Fin n) :
    conj (z j) * (rowModel B z).drift j =
      (↑(-((n : ℝ) - 1 + B j j) * masses z j) : ℂ) := by
  simp only [rowModel, ofReal_mul, ofReal_neg, mass_cast]
  ring

theorem model_ordinary (B : Cov n) (z : Row n) (j k : Fin n) :
    (rowModel B z).ordinary z j k =
      (↑(-2 * (1 + B j k - delta j k) * masses z j * masses z k) : ℂ) := by
  simp only [RowData.ordinary, rowModel, ofReal_mul, ofReal_neg, ofReal_ofNat, mass_cast]
  ring

theorem model_hermitian (B : Cov n) (z : Row n) (j k : Fin n) :
    (rowModel B z).hermitian z j k =
      (↑(2 * delta j k * masses z j + 2 * (B j k - delta j k) * masses z j * masses z k) : ℂ) := by
  simp only [RowData.hermitian, rowModel, ofReal_add, ofReal_mul, ofReal_ofNat, mass_cast]
  by_cases h : j = k <;> simp [delta, h] <;> ring

theorem model_radial (B : Cov n) (z : Row n) :
    ((rowModel B z).polar z).radial = (jointData (masses z)).radial := by
  funext j
  simp only [RowData.polar, model_drift, ofReal_re, jointData]
  have H : ((rowModel B z).zb j j).re = 2 + 2 * (B j j - 1) * masses z j := by
    simp [rowModel, delta, ← mass_cast]
  rw [H]
  ring

theorem model_rr (B : Cov n) (z : Row n) :
    ((rowModel B z).polar z).rr = (jointData (masses z)).rr := by
  funext j k
  simp only [RowData.polar, model_hermitian, model_ordinary, ofReal_re, jointData, delta]
  split
  · subst k; ring
  · ring

theorem model_angle (B : Cov n) (z : Row n) :
    ((rowModel B z).polar z).angle = 0 := by
  funext j
  simp [RowData.polar, model_drift, model_ordinary]

theorem model_ra (B : Cov n) (z : Row n) :
    ((rowModel B z).polar z).ra = 0 := by
  funext j k
  simp [RowData.polar, model_hermitian, model_ordinary]

theorem model_aa (B : Cov n) (z : Row n) (hz : ∀ i, 0 < masses z i) (j k : Fin n) :
    ((rowModel B z).polar z).aa j k = (jointData (masses z)).aa j k + 2 * B j k := by
  simp only [RowData.polar, model_hermitian, model_ordinary, ofReal_re, jointData, delta]
  have hj := hz j
  have hk := hz k
  split
  · subst k; field_simp; ring
  · field_simp; ring

end FlagAreas.Geometry
