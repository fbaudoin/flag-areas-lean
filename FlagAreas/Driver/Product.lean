module

public import FlagAreas.Driver.Error

/-! A bounded exponential product and its predictable factors. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {F : S → S → ℝ} {G : S → S → ℂ} {a : ℝ} {w : ℝ → S}

def wave (x : ℝ) : ℂ := Complex.exp (↑x * Complex.I)

theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  rw [wave,wave,wave,Complex.ofReal_add,add_mul,Complex.exp_add]

def step (F : S → S → ℝ) (G : S → S → ℂ) (w : ℝ → S) (s t : ℝ) :=
  F (w s) (w t) - (G (w s) (w s)).im * (t-s)

def partialSum (F : S → S → ℝ) (G : S → S → ℂ) (w : ℝ → S)
    (M : Mesh T) (N j : ℕ) :=
  ∑ i ∈ Finset.range j, step F G w (M.time N i) (M.time N (i+1))

def running (F : S → S → ℝ) (G : S → S → ℂ) (a : ℝ) (w : ℝ → S)
    (M : Mesh T) (N j : ℕ) :=
  (Real.exp (-a*(T-M.time N j)) : ℂ) * wave (partialSum F G w M N j)

def before (F : S → S → ℝ) (G : S → S → ℂ) (a : ℝ) (w : ℝ → S)
    (M : Mesh T) (N j : ℕ) :=
  (Real.exp (-a*(T-M.time N (j+1))) : ℂ) *
    wave (partialSum F G w M N j -
      (G (w (M.time N j)) (w (M.time N j))).im * (M.time N (j+1)-M.time N j))

theorem before_bound (ha : 0 ≤ a) (ht : 0 ≤ T) {N j : ℕ} (hj : j < M.size N) :
    ‖before F G a w M N j‖ ≤ 1 := by
  rw [before,norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg
    (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
    (sub_nonneg.mpr (M.mem ht (Nat.succ_le_of_lt hj)).2)

theorem after_step (F : S → S → ℝ) (G : S → S → ℂ) (a : ℝ) (w : ℝ → S)
    (M : Mesh T) (N j : ℕ) :
    running F G a w M N (j+1) =
      before F G a w M N j * wave (F (w (M.time N j)) (w (M.time N (j+1)))) := by
  rw [running,before,mul_assoc,← wave_add]
  simp only [partialSum,Finset.sum_range_succ,step]
  congr 2
  ring

theorem before_step (hd : ∀ x, (G x x).re = -a) (F : S → S → ℝ) (w : ℝ → S)
    (M : Mesh T) (N j : ℕ) :
    running F G a w M N j =
      before F G a w M N j * Complex.exp
        (G (w (M.time N j)) (w (M.time N j)) * ↑(M.time N (j+1)-M.time N j)) := by
  simp only [running,before,wave,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  let c := G (w (M.time N j)) (w (M.time N j))
  have he : c = ↑(-a) + ↑c.im * Complex.I := by rw [← hd (w (M.time N j))];exact
    (Complex.re_add_im c).symm
  unfold c at he
  conv_rhs => rhs; lhs; rw [he]
  push_cast
  ring

def centeredStep (F : S → S → ℝ) (G : S → S → ℂ) (w : ℝ → S) (s t : ℝ) :=
  wave (F (w s) (w t)) - 1 - ∫ u in s..t, G (w s) (w u)

def discrete (F : S → S → ℝ) (G : S → S → ℂ) (a : ℝ) (w : ℝ → S)
    (M : Mesh T) (N : ℕ) :=
  ∑ j ∈ Finset.range (M.size N), before F G a w M N j *
    centeredStep F G w (M.time N j) (M.time N (j+1))

def residual (F : S → S → ℝ) (G : S → S → ℂ) (a : ℝ) (w : ℝ → S)
    (M : Mesh T) (N : ℕ) :=
  running F G a w M N (M.size N) - ↑(Real.exp (-a*T)) - discrete F G a w M N

theorem residual_bound (ha : 0 ≤ a) (ht : 0 ≤ T) (hd : ∀ x, (G x x).re = -a)
    (F : S → S → ℝ) (w : ℝ → S) (M : Mesh T) (N : ℕ) :
    ‖residual F G a w M N‖ ≤
      ∑ j ∈ Finset.range (M.size N), ‖oneError G w (M.time N j) (M.time N (j+1))‖ := by
  have H : running F G a w M N 0 = ↑(Real.exp (-a*T)) := by
    simp [running,M.start,partialSum,wave]
  rw [residual,← H,← Finset.sum_range_sub (running F G a w M N),discrete,
    ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [after_step,before_step hd,centeredStep]
  convert (show ‖before F G a w M N j * oneError G w (M.time N j) (M.time N (j+1))‖ ≤ _
    from (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (before_bound ha ht (Finset.mem_range.mp hj)))) using 2
  unfold oneError
  ring

variable [MetricSpace S] [CompactSpace S]

theorem residual_dom (ha : 0 ≤ a) (ht : 0 ≤ T) (hd : ∀ x, (G x x).re = -a)
    (hg : Continuous (Function.uncurry G)) :
    ∃ C : ℝ, ∀ w : ℝ → S, Continuous w → ∀ N, ‖residual F G a w M N‖ ≤ C := by
  obtain ⟨C,hc,hC⟩ := gap_bound hg T
  refine ⟨C*T,fun w hw N => (residual_bound ha ht hd F w M N).trans
    (sum_error hg hw M ht N hc ?_)⟩
  intro j hj u hu
  exact hC _ ⟨⟨trivial,M.mem ht hj.le⟩,trivial,(M.nonneg ht N j).trans hu.1,
    hu.2.trans (M.mem ht (Nat.succ_le_of_lt hj)).2⟩

theorem residual_zero (ha : 0 ≤ a) (ht : 0 ≤ T) (hd : ∀ x, (G x x).re = -a)
    (hg : Continuous (Function.uncurry G)) (hw : Continuous w) :
    Tendsto (residual F G a w M) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let c := ε / (T+1)
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [gap_small hg M ht hw.continuousOn hc] with N hN
  rw [dist_zero_right]
  refine lt_of_le_of_lt ((residual_bound ha ht hd F w M N).trans
    (sum_error hg hw M ht N hc.le hN)) ?_
  unfold c
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  nlinarith

end FlagAreas.Driver
