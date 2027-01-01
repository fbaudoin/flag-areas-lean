module

public import FlagAreas.Geometry.FrameData

/-! Additivity of the polar operator in the underlying complex row data. -/

open Complex
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ} {ι : Type*} [Fintype ι]

def sumRows (c : ι → RowData n) : RowData n where
  drift j := ∑ i, (c i).drift j
  zz j k := ∑ i, (c i).zz j k
  zb j k := ∑ i, (c i).zb j k

def sumData (c : ι → Characteristics n) : Characteristics n where
  radial j := ∑ i, (c i).radial j
  angle j := ∑ i, (c i).angle j
  rr j k := ∑ i, (c i).rr j k
  aa j k := ∑ i, (c i).aa j k
  ra j k := ∑ i, (c i).ra j k

theorem sumRows_polar (c : ι → RowData n) (z : Row n) :
    (sumRows c).polar z = sumData (fun i => (c i).polar z) := by
  ext <;> simp only [sumRows, RowData.polar, RowData.ordinary, RowData.hermitian,
    sumData, Finset.mul_sum, re_sum, im_sum, Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_add, sub_div]

theorem sumData_apply (c : ι → Characteristics n) (x a : Coord n)
    (f : Coord n → Coord n → ℂ) :
    (sumData c).apply f x a = ∑ i, (c i).apply f x a := by
  unfold Characteristics.apply
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_add_distrib]
  congr 1
  · simp only [sumData, ofReal_sum, Finset.sum_mul, Finset.sum_add_distrib]
  · conv_rhs => rw [Finset.sum_comm]
    simp only [sumData, ofReal_sum, Finset.sum_mul, Finset.sum_div, Finset.sum_add_distrib]

def singleRow (v w : Row n) : RowData n where
  drift j := w j / 2
  zz j k := v j * v k
  zb j k := v j * conj (v k)

def field (z : Row n) (H : Mat n) : Row n := fun j => entry z j H

theorem matrixData_sum (D : Directions n) (z : Row n) :
    matrixData D z = sumRows (fun i => sumRows (fun l =>
      singleRow (field z (D i l)) (field z ((D i l)^2)))) := by
  unfold matrixData sumRows singleRow field
  congr 1
  funext j
  simp only [map_sum, Finset.mul_sum, one_mul, div_eq_mul_inv, mul_comm]

end FlagAreas.Geometry
