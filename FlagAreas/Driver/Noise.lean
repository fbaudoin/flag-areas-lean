module

public import FlagAreas.Driver.Jets

/-! Conditional characteristic function of the stochastic anti-development. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

abbrev Noise (n : ℕ) (Ω : Type*) := Fin n → Fin n → ℝ → Ω → ℝ

def Developed (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (U : ℝ → Ω → Frame n)
    (B : Noise n Ω) := ∀ i j, Integral P ℱ U (increment (direction i j)) (B i j)

variable {B : Noise n Ω} [IsProbabilityMeasure P]

theorem developed_exists (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U) :
    ∃ B, Developed P ℱ U B := by
  choose B h using fun i j : Fin n =>
    integral_exists p hp (increment_smooth (direction i j)) (increment_zero _)
  exact ⟨B,h⟩

def energy (D : Directions n) (K : Mat n) := (∑ i, ∑ j, (metric K (D i j))^2) / 2

theorem increment_drift (hD : ∀ i j, Skew (D i j)) {K : Mat n} (hk : Skew K) (V : Frame n) :
    drift D (increment K) V V = -↑(energy D K) := by
  simpa [energy] using symbol (f := increment K) D V
    (v := fun i j => metric K (D i j)) (w := fun _ _ => 0)
    (fun i j => increment_jet hk (hD i j) V)

theorem scalar {V : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (h : TendstoInMeasure P V atTop Y) (c : ℝ) :
    TendstoInMeasure P (fun i x => c * V i x) atTop (fun x => c * Y x) :=
  mul h (fun _ => c) (C := ‖c‖ + 1) (by positivity) (fun _ => by linarith)

theorem Developed.linear (h : Developed P ℱ U B) (u : Fin n → Fin n → ℝ) :
    Integral P ℱ U (increment (combine u)) (fun t x => ∑ i, ∑ j, u i j * B i j t x) := by
  constructor
  · intro t ht
    let _ := ℱ t.toNNReal
    exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      ((h i j).1 t ht).const_mul _
  intro t ht M
  apply (sum Finset.univ fun i _ => sum Finset.univ fun j _ =>
    scalar ((h i j).2 _ ht M) (u i j)).congr_left
  intro N
  filter_upwards with x
  simp only [meshSum,increments,view,increment,metric_combine,Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]


theorem Developed.characteristic (h : Developed P ℱ U B) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hD : ∀ i j, Skew (D i j))
    (hs : 0 ≤ s) (ht : s ≤ t) (hA : MeasurableSet[ℱ s.toNNReal] A)
    (u : Fin n → Fin n → ℝ) :
    (∫ x in A, wave (∑ i, ∑ j, u i j * (B i j t x - B i j s x)) ∂P) =
      ↑(P.real A) * ↑(Real.exp (-energy D (combine u) * (t-s))) := by
  let M := Mesh.uniform (t-s)
  have he := increment_drift hD (combine_skew u)
  have ha : 0 ≤ energy D (combine u) := by unfold energy; positivity
  conv_lhs => simp only [mul_sub,Finset.sum_sub_distrib]
  apply characteristic_limit p hp (increment_smooth (combine u)) (increment_zero _)
    hs hA ha (fun V => by rw [he]; simp) (sub_nonneg.mpr ht) M
  have H := (h.linear u).interval hs (sub_nonneg.mpr ht) M
  rw [sub_add_cancel] at H
  apply H.congr_left
  intro N
  filter_upwards with x
  simp [partialSum,step,he,meshSum,increments]

theorem full_energy (u : Fin n → Fin n → ℝ) :
    energy direction (combine u) = (∑ i, ∑ j, (u i j)^2)/2 := by
  simp [energy,metric_combine_direction]

end FlagAreas.Driver
