module

public import FlagAreas.Rotate.Rows

/-! Simultaneous predictable rotation of finitely many driving coordinates. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Rotate

open Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {r : Fin n} {φ : Mat n → ℝ} {K : Coefficients n} {δ : ℝ}


abbrev Family (n : ℕ) := Axes n → Coefficients n

variable {F : Family n} {d : Rates n} {Y : Noise n Ω}

def mixture (F : Family n) (u : Vector n) : Coefficients n :=
  fun i j V => ∑ l, u l * F l i j V

structure Rotation (r : Fin n) (F : Family n) (c d : Rates n) : Prop where
  regular : ∀ l, Regular r (F l)
  rates : ∀ (V : Frame n), InChart V r → ∀ u, rate c (row (mixture F u) V) = rate d u

def Transform (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (U : ℝ → Ω → Frame n)
    (F : Family n) (Y : Noise n Ω) := ∀ i j, Integral P ℱ U (Driver.firstOrder (F (i,j))) (Y i j)

theorem Rotation.mix (h : Rotation r F c d) (u : Vector n) : Regular r (mixture F u) := by
  constructor
  · intro i j V hv
    exact ContDiffAt.sum fun l _ =>
      contDiffAt_const.mul ((h.regular l).smooth i j V hv)
  intro V hv i j
  exact Finset.sum_eq_zero fun l _ => by rw [(h.regular l).outside V hv,mul_zero]

theorem mix_pair (F : Family n) (u : Vector n) (z : Mat n × Mat n) :
    Driver.firstOrder (mixture F u) z = ∑ l, u l * Driver.firstOrder (F l) z := by
  simp only [Driver.firstOrder,mixture,Driver.weighted,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]

theorem Transform.mix (h : Transform P ℱ U F Y) (u : Vector n) :
    Integral P ℱ U (Driver.firstOrder (mixture F u))
      (fun t x => ∑ l : Axes n, u l * Y l.1 l.2 t x) := by
  constructor
  · intro t ht
    let _ := ℱ t.toNNReal
    exact Finset.measurable_fun_sum _ fun l _ => ((h l.1 l.2).1 t ht).const_mul _
  intro t ht M
  apply (Driver.sum (Finset.univ : Finset (Axes n)) fun l _ =>
    scalar ((h l.1 l.2).2 _ ht M) (u l)).congr_left
  intro N
  filter_upwards with x
  simp only [meshSum,increments,view,mix_pair,Finset.mul_sum]
  rw [Finset.sum_comm]

omit [IsProbabilityMeasure P] in
theorem Transform.meas (h : Transform P ℱ U F Y) (hs : 0 ≤ s) (i j : Fin n) :
    Measurable (Y i j s) :=
  ((h i j).1 s hs).mono (ℱ.le _) le_rfl

theorem Transform.char (h : Transform P ℱ U F Y) (rot : Rotation r F c d)
    (b : Developed P ℱ U B) (hb : Brownian P ℱ B c) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hi : Inside P U r)
    (hs : 0 ≤ s) (ht : s ≤ t) (hA : MeasurableSet[ℱ s.toNNReal] A) (u : Vector n) :
    (∫ x in A, wave (dot u (Driver.delta Y s t x)) ∂P) =
      ↑(P.real A) * ↑(Real.exp (-rate d u * (t-s))) := by
  have H := (rot.mix u).characteristic b hb p hp hi (h.mix u)
    (fun V hv => rot.rates V hv u) hs ht hA
  simpa only [dot,Driver.delta,mul_sub,Finset.sum_sub_distrib] using H


theorem Transform.law (h : Transform P ℱ U F Y) (rot : Rotation r F c d)
    (b : Developed P ℱ U B) (hb : Brownian P ℱ B c) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hi : Inside P U r) : IncrementLaw P ℱ Y d := by
  intro s t hs ht A hA
  have hm : Measurable (Driver.delta Y s t) :=
    Measurable.of_eval fun i => (h.meas (hs.trans ht) i.1 i.2).sub (h.meas hs _ _)
  have : IsFiniteMeasure (P A • gaussian d (t-s).toNNReal) := ⟨by simp⟩
  apply (MeasurableEquiv.toLp 2 (Axes n → ℝ)).map_measurableEquiv_injective
  apply Measure.ext_of_charFun
  funext u
  rw [MeasurableEquiv.coe_toLp,Measure.map_map (WithLp.measurable_toLp _ _) hm,
    Measure.map_smul _ (WithLp.measurable_toLp _ _).aemeasurable,charFun_apply,charFun_apply,
    integral_map ((WithLp.measurable_toLp _ _).comp hm).aemeasurable (by fun_prop),
    integral_smul_measure,integral_map (WithLp.measurable_toLp _ _).aemeasurable (by fun_prop),
    Complex.real_smul]
  have H := h.char rot b hb p hp hi hs ht hA u.ofLp
  have E := gaussian_dot d (t-s).toNNReal u.ofLp
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr ht)] at E
  rw [← E] at H
  simpa [dot,wave,PiLp.inner_apply,Measure.real] using H


theorem Rotation.exists (rot : Rotation r F c d)
    (b : Developed P ℱ U B) (hb : Brownian P ℱ B c) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hi : Inside P U r) :
    ∃ Y, Transform P ℱ U F Y ∧ Brownian P ℱ Y d := by
  choose X hx using fun i j : Fin n => (rot.regular (i,j)).pair.exists_integral p hp hi
  have H := Transform.law hx rot b hb p hp hi
  have h4 := H.fourth_of_meas (fun _ ht => Transform.meas hx ht)
  let Y i j := pastLimit (X i j)
  have hy : Transform P ℱ U F Y := fun i j => (hx i j).past (h4 i j)
  refine ⟨Y,hy,fun i j => (hy i j).1,?_,hy.law rot b hb p hp hi⟩
  apply ae_all_iff.mpr; intro i
  apply ae_all_iff.mpr; intro j
  exact ((hy i j).start (rot.regular (i,j)).pair.diag).and (Driver.regular (h4 i j)).1

end FlagAreas.Rotate
