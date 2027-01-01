module

public import FlagAreas.Bundle.Cover
public import FlagAreas.Geometry.Metric

/-! The connection one-form on the diagonal torus bundle. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Bundle

variable {n : ℕ} {r : Fin n}
variable {A B D : Mat n} {U : Frame n}

open Complex

/-- Ambient extension of the connection. Tangent vectors at U are U A with A skew. -/
def eta (U : Mat n) : Mat n →ₗ[ℝ] (Fin n → ℝ) where
  toFun D j := (Uᴴ * D) j j |>.im
  map_add' D E := by ext j; simp [mul_add]
  map_smul' c D := by ext j; simp

theorem eta_apply (U D : Mat n) (j : Fin n) :
    eta U D j = (∑ i, conj (U i j) * D i j).im := rfl

theorem form (U D : Mat n) (j : Fin n) :
    (eta U D j : ℂ) = (∑ i, (conj (U i j) * D i j - U i j * conj (D i j))) / (2 * I) := by
  rw [eta_apply,Complex.im_sum,Complex.ofReal_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply (eq_div_iff (by simp : (2 : ℂ) * I ≠ 0)).mpr
  apply Complex.ext <;> simp
  ring

theorem body (U : Frame n) (A : Mat n) (j : Fin n) :
    eta U ((U : Mat n) * A) j = (A j j).im := by
  change (((U : Mat n)ᴴ * ((U : Mat n) * A)) j j).im = _
  have H : (U : Mat n)ᴴ * (U : Mat n) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  rw [← mul_assoc,H,one_mul]

theorem invariant (U : Frame n) (D : Mat n) (z : Torus n) :
    eta (U * phaseMatrix z : Frame n) (D * (phaseMatrix z : Mat n)) = eta U D := by
  funext j
  rw [eta_apply,eta_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [rotate_entry,map_mul]
  change _ * (D * diagonal (fun k => (z k : ℂ))) i j = _
  rw [mul_diagonal]
  calc
    _ = conj (U i j) * D i j * (conj (z j : ℂ) * z j) := by ring
    _ = _ := by rw [mul_comm (conj (z j : ℂ)),Complex.mul_conj];simp

def angle (i : Fin n) : Mat n := single i i I

theorem angular (U : Frame n) (i j : Fin n) :
    eta U ((U : Mat n) * angle i) j = if j = i then 1 else 0 := by
  rw [body,angle]
  by_cases h : j = i
  · subst j; simp
  simp [h,Ne.symm h]

theorem kernel (U : Frame n) (ha : Skew A) :
    eta U ((U : Mat n) * A) = 0 ↔ Horizontal A := by
  rw [horizontal_iff ha]
  simp only [funext_iff,body,Pi.zero_apply,metric_vertical]
  simp

end FlagAreas.Bundle
