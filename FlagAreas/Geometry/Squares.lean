module

public import FlagAreas.Geometry.Chain
public import FlagAreas.Geometry.PolarSum

/-! The half-sum of second derivatives along matrix exponential curves. -/

open Complex
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ}

private theorem im_ratio (z v : ℂ) : (v / z).im = (conj z * v).im / ‖z‖^2 := by
  rw [div_im, ← normSq_eq_norm_sq]
  simp
  ring

private theorem im_ratio_sq (z v : ℂ) :
    ((v / z)^2).im = (conj z * conj z * (v * v)).im / (‖z‖^2)^2 := by
  rw [div_pow, im_ratio, norm_pow]
  simp only [sq, map_mul, mul_assoc]

theorem singleRow_polar (z v w : Row n) :
    (singleRow v w).polar z =
      curveData (fun j => 2 * (conj (z j) * v j).re) (fun j => (v j / z j).im)
        (fun j => 2 * ((v j * conj (v j)).re + (conj (z j) * w j).re))
        (fun j => (w j / z j - (v j / z j)^2).im) := by
  apply Characteristics.ext
  · funext j
    simp only [RowData.polar, singleRow, curveData, ← mul_div_assoc, div_ofNat_re]
    ring
  · funext j
    simp only [RowData.polar, RowData.ordinary, singleRow, curveData, ← mul_div_assoc,
      div_ofNat_im, sub_im, im_ratio_sq, im_ratio, masses]
    ring
  · funext j k
    simp only [RowData.polar, RowData.ordinary, RowData.hermitian, singleRow, curveData,
      mul_re, mul_im, conj_re, conj_im]
    ring
  · funext j k
    simp only [RowData.polar, RowData.ordinary, RowData.hermitian, singleRow, curveData,
      im_ratio, masses, mul_re, mul_im, conj_re, conj_im]
    ring
  · funext j k
    simp only [RowData.polar, RowData.ordinary, RowData.hermitian, singleRow, curveData,
      im_ratio, masses, mul_re, mul_im, conj_re, conj_im]
    ring

def movingMass (U : Frame n) (r : Fin n) (H : Mat n) (s : ℝ) : Coord n :=
  masses (flow U H s r)

def movingPhase (U : Frame n) (r : Fin n) (a : Coord n) (H : Mat n) (s : ℝ) : Coord n :=
  fun j => localPhase (a j) (U r j) (flow U H s r j)

def secondAlong (U : Frame n) (r : Fin n) (a : Coord n) (H : Mat n) (f : Test n) : ℂ :=
  deriv (deriv (fun s => f (movingMass U r H s) (movingPhase U r a H s))) 0

theorem secondAlong_eq (U : Frame n) (r : Fin n) (a : Coord n) (H : Mat n)
    (hu : InChart U r) (f : Test n)
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (weights U r, a)) :
    secondAlong U r a H f / 2 =
      ((singleRow (field (U r) H) (field (U r) (H^2))).polar (U r)).apply f (weights U r) a := by
  rw [singleRow_polar]
  exact chain_ito (X := movingMass U r H) (A := movingPhase U r a H) hf
    (fun j => (entry_flow U H r j).mass) (fun j => (entry_flow U H r j).phase (a j) (hu j))

def squares (D : Directions n) (U : Frame n) (r : Fin n) (a : Coord n) (f : Test n) : ℂ :=
  (∑ i, ∑ l, secondAlong U r a (D i l) f) / 2

theorem squares_eq (D : Directions n) (U : Frame n) (r : Fin n) (a : Coord n)
    (hu : InChart U r) (f : Test n)
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (weights U r, a)) :
    squares D U r a f = ((matrixData D (U r)).polar (U r)).apply f (weights U r) a := by
  simp only [squares, Finset.sum_div, secondAlong_eq U r a _ hu f hf, matrixData_sum,
    sumRows_polar, sumData_apply]


private theorem static_jet (c : ℝ) : Jet (fun _ => c) c 0 0 :=
  ⟨rfl, Filter.Eventually.of_forall fun _ => differentiableAt_const _,
    hasDerivAt_const _ _, by simp; exact hasDerivAt_const _ _⟩

private theorem curveData_radial (v b w c x a : Coord n) (g : Coord n → ℂ) :
    (curveData v b w c).apply (fun y _ => g y) x a =
      (curveData v 0 w 0).apply (fun y _ => g y) x a := by
  simp [Characteristics.apply, curveData, D]

theorem secondAlong_radial (U : Frame n) (r : Fin n) (a : Coord n) (H : Mat n)
    (g : Coord n → ℂ)
    (hf : ContDiffAt ℝ 2 (fun p : Coord n × Coord n => g p.1) (weights U r, a)) :
    secondAlong U r a H (fun y _ => g y) / 2 =
      ((singleRow (field (U r) H) (field (U r) (H^2))).polar (U r)).apply
        (fun y _ => g y) (weights U r) a := by
  rw [singleRow_polar, curveData_radial]
  exact chain_ito (f := fun y _ => g y) (X := movingMass U r H) (A := fun _ => a) hf
    (fun j => (entry_flow U H r j).mass) (fun j => static_jet (a j))

/-- Radial functions are independent of every branch choice, including at a zero. -/
theorem squares_radial (D : Directions n) (U : Frame n) (r : Fin n) (a : Coord n)
    (g : Coord n → ℂ)
    (hf : ContDiffAt ℝ 2 (fun p : Coord n × Coord n => g p.1) (weights U r, a)) :
    squares D U r a (fun y _ => g y) =
      ((matrixData D (U r)).polar (U r)).apply (fun y _ => g y) (weights U r) a := by
  simp only [squares, Finset.sum_div, secondAlong_radial U r a _ g hf, matrixData_sum,
    sumRows_polar, sumData_apply]

end FlagAreas.Geometry
