module

public import FlagAreas.Girsanov.Gaussian
public import FlagAreas.Girsanov.Tilt

/-! Discrete exponential and shifted Fourier factor on a deterministic mesh. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Girsanov

open Driver Rotate ProbabilityTheory

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {R : ℝ → Ω → Rotate.Vector n} {u : Rotate.Vector n}

def accum (g : Rotate.Vector n → ℝ) (R : ℝ → Ω → Rotate.Vector n)
    (s : ℝ) (M : Mesh T) (N j : ℕ) (x : Ω) :=
  ∑ i ∈ Finset.range j, g (R (M.time N i+s) x) * (M.time N (i+1)-M.time N i)

def changeLog (c : Rates n) (R : ℝ → Ω → Rotate.Vector n) (B : Noise n Ω)
    (s : ℝ) (M : Mesh T) (N j : ℕ) (x : Ω) :=
  Rotate.running R B s M N j x - accum (Rotate.rate c) R s M N j x

def argument (c : Rates n) (R : ℝ → Ω → Rotate.Vector n) (B : Noise n Ω)
    (u : Rotate.Vector n) (s : ℝ) (M : Mesh T) (N j : ℕ) (x : Ω) :=
  dot u (Driver.delta B s (M.time N j+s) x) - accum (cov c u) R s M N j x

def multiplier (c : Rates n) (R : ℝ → Ω → Rotate.Vector n) (B : Noise n Ω)
    (u : Rotate.Vector n) (s : ℝ) (M : Mesh T) (N j : ℕ) (x : Ω) :=
  (↑(Real.exp (changeLog c R B s M N j x)) : ℂ) * wave (argument c R B u s M N j x)

omit m in
theorem delta_add (u : Rotate.Vector n) (B : Noise n Ω) (s t T : ℝ) (x : Ω) :
    dot u (Driver.delta B s T x) = dot u (Driver.delta B s t x) + dot u (Driver.delta B t T x) := by
  simp only [dot,Driver.delta,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit m in
theorem next (M : Mesh T) (N j : ℕ) (x : Ω) :
    multiplier c R B u s M N (j+1) x = multiplier c R B u s M N j x *
      factor c ((M.time N (j+1)+s)-(M.time N j+s)) u (R (M.time N j+s) x)
        (Driver.delta B (M.time N j+s) (M.time N (j+1)+s) x) := by
  rw [multiplier,multiplier,factor,mul_mul_mul_comm,← Complex.ofReal_mul,← Real.exp_add,← wave_add]
  congr 2
  · apply congrArg Real.exp
    simp only [changeLog,Rotate.running,accum,Finset.sum_range_succ,add_sub_add_right_eq_sub]
    ring
  · unfold argument accum
    rw [Finset.sum_range_succ,delta_add u B s (M.time N j+s)]
    ring

theorem cov_cont (c : Rates n) (u : Rotate.Vector n) : Continuous (cov c u) := by
  unfold cov; fun_prop

omit [IsProbabilityMeasure P] in
theorem accum_meas (h : Observed ℱ R) (hs : 0 ≤ s) (ht : 0 ≤ T) (M : Mesh T) (N j : ℕ)
    {g : Rotate.Vector n → ℝ} (hg : Continuous g) :
    Measurable[ℱ (M.time N j+s).toNNReal] (accum g R s M N j) := by
  have H (i : ℕ) (hi : i < j) :=
    (h _ (add_nonneg (M.nonneg ht N i) hs)).mono
      (ℱ.mono (Real.toNNReal_mono (add_le_add_left (M.mono ht N hi.le) s))) le_rfl
  let _ := ℱ (M.time N j+s).toNNReal
  exact Finset.measurable_fun_sum _ fun i hi =>
    (hg.measurable.comp (H i (Finset.mem_range.mp hi))).mul_const _

omit [IsProbabilityMeasure P] in
theorem mult_meas (b : Brownian P ℱ B c) (h : Observed ℱ R)
    (hs : 0 ≤ s) (ht : 0 ≤ T) (M : Mesh T) (N j : ℕ) (u : Rotate.Vector n) :
    Measurable[ℱ (M.time N j+s).toNNReal] (multiplier c R B u s M N j) := by
  have h₁ := running_meas b h hs ht M N j
  have h₂ := accum_meas h hs ht M N j (rate_cont c)
  have h₃ := accum_meas h hs ht M N j (cov_cont c u)
  have h₄ := delta_meas b hs (show s ≤ M.time N j+s by linarith [M.nonneg ht N j])
  have hc : Continuous (dot u) := by unfold dot; fun_prop
  have hw : Continuous wave := by unfold wave; fun_prop
  let _ := ℱ (M.time N j+s).toNNReal
  exact (Complex.continuous_ofReal.measurable.comp (h₁.sub h₂).exp).mul
    (hw.measurable.comp ((hc.measurable.comp h₄).sub h₃))

end FlagAreas.Girsanov
