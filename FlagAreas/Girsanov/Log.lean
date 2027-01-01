module

public import FlagAreas.Girsanov.Constant

/-! The logarithmic radius has constant drift on the interior. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Girsanov

open Driver Rotate Polar

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {r : Fin n} {φ : Mat n → ℝ} {K : Coefficients n} {δ : ℝ}



variable {F : Family n} {d : Rates n} {Y : Noise n Ω}

variable (r k : Fin n)

open Complex

theorem log_jet {z v w : ℂ} {f : ℝ → ℂ} (h : Jet f z v w) (hz : z ≠ 0) :
    Jet (fun s => Real.log ‖f s‖ - Real.log ‖z‖) 0 (v / z).re (w / z - (v / z)^2).re := by
  have H {t : ℝ} {a : ℂ} (ha : HasDerivAt f a t) (ht : f t / z ∈ slitPlane) :
      HasDerivAt (fun s => Real.log ‖f s‖ - Real.log ‖z‖) (a / f t).re t := by
    have H := deriv_re ((ha.div_const z).clog_real ht)
    rw [div_div_div_cancel_right₀ hz] at H
    apply H.congr_of_eventuallyEq
    have hn : f t ≠ 0 := by
      intro he
      simp [he] at ht
    filter_upwards [ha.continuousAt.eventually_ne hn] with s hs
    simp [Complex.log_re,Real.log_div (norm_ne_zero_iff.mpr hs) (norm_ne_zero_iff.mpr hz)]
  have ht : f 0 / z ∈ slitPlane := by rw [h.value, div_self hz]; exact one_mem_slitPlane
  have he := h.regular.and ((h.velocity.continuousAt.div_const z).eventually
    (isOpen_slitPlane.mem_nhds ht))
  refine ⟨by simp [h.value],he.mono fun t h' =>
    (H h'.1.hasDerivAt h'.2).differentiableAt,?_,?_⟩
  · simpa only [h.value] using H h.velocity ht
  have hd := deriv_re (h.acceleration.div h.velocity (by rwa [h.value]))
  rw [h.value,h.velocity.deriv,
    show (w * z - v * v) / z ^ 2 = w / z - (v / z)^2 by field_simp] at hd
  exact hd.congr_of_eventuallyEq (he.mono fun t h' => (H h'.1.hasDerivAt h'.2).deriv)

def logRadius (V : Mat n) := Real.log ‖V r k‖

def logField : Coefficients n := fun i j V => (noise (V r) k i j / V r k).re

def accel (V : Frame n) (i j : Fin n) :=
  (entry (V r) k ((horizontalDir i j)^2) / V r k -
    (horizontalNoise (V r) k i j / V r k)^2).re

theorem radius_jet (V : Frame n) (hv : InChart V r) (i j : Fin n) :
    Jet (fun s => change (logRadius r k) (V,flow V (horizontalDir i j) s)) 0
      (velocity (logField r k) V (horizontalDir i j)) (accel r k V i j) := by
  rw [vel (standard_horizontal n) _ _ _ _ (fun H => (entry (V r) k H / V r k).re)
    (by simp) rfl]
  exact log_jet (entry_flow V _ r k) (hv k)

theorem accel_sum (V : Frame n) (hv : InChart V r) :
    (∑ i, ∑ j, accel r k V i j) / 2 = -((n:ℝ)-1) := by
  have he := horizontal_mul (V r) (V r) k k
  rw [ite_eq_left rfl] at he
  simp only [accel,← Complex.re_sum,Finset.sum_sub_distrib,div_pow,sq (horizontalNoise _ _ _ _),
    ← Finset.sum_div,← map_sum,sum_horizontal_sq,he,map_smul,entry_one,smul_eq_mul,
    zero_div,sub_zero,mul_div_cancel_right₀ _ (hv k)]
  simp
  ring

theorem log_smooth : Smooth r (logRadius r k) := by
  intro V h
  have hv := (pivotProduct_ne r V).mp h k
  exact ((eval_smooth r k).contDiffAt.norm ℝ hv).log (norm_ne_zero_iff.mpr hv)

theorem logField_smooth (i j : Fin n) : Smooth r (logField r k i j) := by
  intro V h
  have H : ContDiff ℝ 2 (fun M : Mat n => noise (M r) k i j) :=
    (eval_smooth r k).comp (contDiff_id.mul (contDiff_const (c := direction i j)))
  exact Complex.reCLM.contDiff.contDiffAt.comp V
    (div_smooth H.contDiffAt (eval_smooth r k).contDiffAt ((pivotProduct_ne r V).mp h k))


def edgeLog : Coefficients n := fun i j V =>
  if i < j then (if j = k then ‖V r i‖ / ‖V r j‖ else 0) -
    (if i = k then ‖V r j‖ / ‖V r i‖ else 0) else 0

theorem edgeLog_smooth (i j : Fin n) : Smooth r (edgeLog r k i j) := by
  intro V h
  have H := (pivotProduct_ne r V).mp h
  have e (i : Fin n) := (eval_smooth r i).contDiffAt.norm ℝ (H i)
  have he (i j : Fin n) : ContDiffAt ℝ 2 (fun W : Mat n => ‖W r i‖ / ‖W r j‖) V :=
    (e i).div (e j) (norm_ne_zero_iff.mpr (H j))
  unfold edgeLog
  split_ifs <;> fun_prop

theorem phase_div_re (a b : ℂ) :
    (a / b).re = (Polar.phase a b).re * (‖a‖ / ‖b‖) := by
  rw [← phase_ratio,Complex.mul_re]; simp

theorem phase_div_im (a b : ℂ) :
    (a * I / b).re = -(Polar.phase a b).im * (‖a‖ / ‖b‖) := by
  rw [mul_div_right_comm,← phase_ratio,Complex.mul_I_re,Complex.mul_im]; simp

theorem pull_log (V : Frame n) (hv : InChart V r) (i j : Fin n) :
    pull (twist r) (edgeLog r k) i j V = logField r k i j V := by
  rw [pull,twist_apply hv]
  simp only [Rotate.row,edgeLog,logField]
  rcases lt_trichotomy i j with h|rfl|h
  · rw [upper k _ h]
    by_cases hj : j = k
    · subst k
      simp only [h,h.not_gt,h.ne,ite_true,ite_false,sub_zero,phase_div_re]
      ring
    by_cases hi : i = k
    · subst k
      simp only [h,h.not_gt,h.ne.symm,ite_true,ite_false,zero_sub,neg_div,
        Complex.neg_re,phase_div_re,phase_swap (V r i) (V r j),Complex.conj_re]
      ring
    simp [hj,hi]
  · rw [noise_diagonal]
    by_cases hi : i = k
    · subst k; simp [mul_div_cancel_left₀ _ (hv i)]
    simp [hi]
  · rw [lower k _ h]
    by_cases hj : j = k
    · subst k
      simp only [h,h.not_gt,h.ne.symm,ite_true,ite_false,zero_add,phase_div_im,
        phase_swap (V r j) (V r i),Complex.conj_im]
      ring
    by_cases hi : i = k
    · subst k
      simp only [h,h.not_gt,h.ne,ite_true,ite_false,add_zero,sub_zero,phase_div_im]
      ring
    simp [hi,hj]

theorem log_equation (h : Equations P ℱ r U Y (Driver.off n)) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem horizontalDir P ℱ U) (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (itoSum (edgeLog r k) U Y M) atTop
      (fun x => logRadius r k (U T x) - logRadius r k (U 0 x) - -((n:ℝ)-1)*T) :=
  h.transform.transfer (rotation r (symmetric_off n)) p hp h.inside (edgeLog_smooth r k)
    (pull_log r k) ht M (constant_drift p hp horizontalDir_skew h.inside
      (log_smooth r k) (logField_smooth r k) (radius_jet r k) (accel_sum r k) ht M)

end FlagAreas.Girsanov
