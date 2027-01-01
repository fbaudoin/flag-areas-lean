module

public import FlagAreas.Stratonovich.Cauchy

/-! Quadratic covariation of two stochastic integrals from their first-order jets. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Stratonovich

open Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

theorem product_jet {f g : ℝ → ℝ} {a b v w : ℝ} (h : Jet f 0 a v) (k : Jet g 0 b w) :
    Jet (fun s => f s * g s) 0 0 (2*(a*b)) := by
  refine ⟨by simp [h.value],(h.regular.and k.regular).mono fun _ ht => ht.1.mul ht.2,?_,?_⟩
  · simpa [h.value,k.value] using! h.velocity.mul k.velocity
  · have H := (h.acceleration.mul k.velocity).add (h.velocity.mul k.acceleration)
    simp only [h.value,k.value,h.velocity.deriv,k.velocity.deriv,mul_zero,zero_mul,zero_add,add_zero] at H
    rw [two_mul]
    exact H.congr_of_eventuallyEq ((h.regular.and k.regular).mono fun t ht =>
      (ht.1.hasDerivAt.mul ht.2.hasDerivAt).deriv)

theorem second_sum {ι : Type*} (I : Finset ι) {Y : ι → ℝ → ℝ} {v : ι → ℝ}
    (h : ∀ i, Jet (Y i) 0 0 (v i)) :
    Jet (fun s => ∑ i ∈ I, Y i s) 0 0 (∑ i ∈ I, v i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨rfl,.of_forall fun _ => differentiableAt_const _,hasDerivAt_const _ _,
      by simp; exact hasDerivAt_const _ _⟩
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    simpa using (h i).add ih

variable {X Y : ℝ → Ω → ℝ} {g : Mat n × Mat n → ℝ}

theorem covariation (h : Integral P ℱ U f X) (k : Integral P ℱ U g Y)
    (hf : ContDiff ℝ 2 f) (hz : ∀ V : Frame n, f (V,V) = 0)
    (hg : ContDiff ℝ 2 g) (hg0 : ∀ V : Frame n, g (V,V) = 0)
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    {v w a b : Frame n → Fin n → Fin n → ℝ}
    (hv : ∀ (V : Frame n) i j, Jet (fun s => f (V,flow V (D i j) s)) 0 (v V i j) (a V i j))
    (hw : ∀ (V : Frame n) i j, Jet (fun s => g (V,flow V (D i j) s)) 0 (w V i j) (b V i j))
    {R : Frame n → ℝ} (hc : Continuous R)
    (hr : ∀ V, (∑ i, ∑ j, v V i j * w V i j) = R V)
    (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (bracket X Y M) atTop (timeIntegral R U T) := by
  have H : Centered D (fun z => f z * g z) R := by
    refine centered_of_jets (fun V i j => product_jet (hv V i j) (hw V i j)) ?_
    intro V
    rw [← hr]
    simp only [← Finset.mul_sum]
    ring
  exact near (bracket_close h k hf hz hg hg0 p hp ht M)
    (H.converges p hp (hf.mul hg) (fun V => by simp [hz]) hc ht M)


theorem driver_bracket (h : Developed P ℱ U B) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hd : ∀ i j, Skew (D i j))
    (i j k l : Fin n) (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (bracket (B i j) (B k l) M) atTop
      (fun _ => T * ∑ a, ∑ b, metric (direction i j) (D a b) * metric (direction k l) (D a b)) := by
  have H := covariation (h i j) (h k l) (increment_smooth _) (increment_zero _)
    (increment_smooth _) (increment_zero _) p hp
    (fun V a b => increment_jet (direction_skew i j) (hd a b) V)
    (fun V a b => increment_jet (direction_skew k l) (hd a b) V)
    continuous_const (fun _ => rfl) ht M
  apply H.congr_right
  filter_upwards with x
  simp only [timeIntegral,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem standard_bracket (h : Developed P ℱ U B) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem direction P ℱ U)
    (i j k l : Fin n) (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (bracket (B i j) (B k l) M) atTop
      (fun _ => if i = k ∧ j = l then T else 0) := by
  simpa [metric_direction,ite_and,eq_comm (a := k) (b := i),eq_comm (a := l) (b := j)] using
    driver_bracket h p hp direction_skew i j k l ht M

end FlagAreas.Stratonovich
