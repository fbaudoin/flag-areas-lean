module

public import FlagAreas.Polar.Pull

/-! The radial drift and the vanishing angular drift in both models. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Polar

open Driver Rotate

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {r : Fin n} {φ : Mat n → ℝ} {K : Coefficients n} {δ : ℝ}



variable {F : Family n} {d : Rates n} {Y : Noise n Ω}

variable (r k : Fin n)

def mass (V : Mat n) := ‖V r k‖ ^ 2

def drift (V : Frame n) := 2 * (1 - (n:ℝ) * mass r k V)

def acceleration (D : Directions n) (V : Frame n) (i j : Fin n) :=
  let v := entry (V r) k (D i j)
  let w := entry (V r) k ((D i j)^2)
  2 * ((v * conj v).re + (conj (V r k) * w).re)

def turn (D : Directions n) (V : Frame n) (i j : Fin n) :=
  let v := entry (V r) k (D i j)
  let w := entry (V r) k ((D i j)^2)
  (w / V r k - (v / V r k)^2).im

theorem acceleration_sum {C : Cov n} (V : Frame n)
    (h : matrixData D (V r) = rowModel C (V r)) :
    (∑ i, ∑ j, acceleration r k D V i j) / 2 = drift r k V := by
  have H := congrFun (model_radial C (V r)) k
  rw [← h,matrixData_sum] at H
  simp only [sumRows_polar,sumData,singleRow_polar,curveData] at H
  simp only [Finset.sum_div,acceleration]
  exact H

theorem turn_sum {C : Cov n} (V : Frame n) (h : matrixData D (V r) = rowModel C (V r)) :
    (∑ i, ∑ j, turn r k D V i j) / 2 = 0 := by
  have H := congrFun (model_angle C (V r)) k
  rw [← h,matrixData_sum] at H
  simp only [sumRows_polar,sumData,singleRow_polar,curveData] at H
  simp only [Finset.sum_div,turn]
  exact H

theorem vel (hD : Standard D) (G : Coefficients n) (V : Frame n) (i j : Fin n)
    (R : Mat n → ℝ) (hz : R 0 = 0) (he : G i j V = R (direction i j)) :
    velocity G V (D i j) = R (D i j) := by
  rcases hD i j with h|⟨_,h⟩
  · rw [h,velocity_direction,he]
  simp [h,velocity,metric,hz]

theorem mass_jet (hD : Standard D) (V : Frame n) (i j : Fin n) :
    Jet (fun s => change (mass r k) (V,flow V (D i j) s)) 0
      (velocity (massField r k) V (D i j)) (acceleration r k D V i j) := by
  rw [vel hD _ _ _ _ (fun H => 2 * (conj (V r k) * entry (V r) k H).re) (by simp) rfl]
  have h := (entry_flow V (D i j) r k).mass
  refine ⟨by simp [change], h.regular.mono fun _ hr => hr.sub_const (mass r k V),h.velocity.sub_const (mass r k V),?_⟩
  exact h.acceleration.congr_of_eventuallyEq
    (h.regular.mono fun _ hr => (hr.hasDerivAt.sub_const (mass r k V)).deriv)

theorem mass_smooth : ContDiff ℝ 2 (mass r k) := (eval_smooth r k).norm_sq ℝ

theorem massField_smooth (i j : Fin n) : ContDiff ℝ 2 (massField r k i j) := by
  have H : ContDiff ℝ 2 (fun V : Mat n => noise (V r) k i j) :=
    (eval_smooth r k).comp (contDiff_id.mul (contDiff_const (c := direction i j)))
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp
    ((Complex.conjCLE.contDiff.comp (eval_smooth r k)).mul H))

theorem drift_cont : Continuous (drift r k) :=
  continuous_const.mul (continuous_const.sub (continuous_const.mul
    ((mass_smooth r k).continuous.comp continuous_subtypeVal)))

end FlagAreas.Polar
