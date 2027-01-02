module

public import FlagAreas.TwoPoint.Prescribed
public import FlagAreas.JacobiProcess.Specialize

/-! The conventions of the §4.3 display, with all barycentric coordinates retained. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Dirichlet
open FlagAreas.JacobiProcess

@[expose] public noncomputable section

namespace FlagAreas.TwoPoint

variable {n : ℕ}

/-- The manuscript parameter κ. The corresponding shape is κ + 1/2. -/
def kappa (u : Coord n) : Coord n := fun i => 1/2 + |u i|

theorem shape_eq (u : Coord n) (i : Fin n) :
    (shapes u i : ℝ) = kappa u i + 1/2 := by
  change 1 + |u i| = 1/2 + |u i| + 1/2
  ring

/-- Density with respect to Lebesgue measure in the first n−1 coordinates. -/
def W (κ y : Coord n) :=
  Real.Gamma ((∑ i, κ i) + (n : ℝ)/2) / (∏ i, Real.Gamma (κ i + 1/2)) *
    ∏ i, y i ^ (κ i - 1/2)

theorem weight_eq (u y : Coord n) : weight u y = W (kappa u) y := by
  have a (i : Fin n) : kappa u i + 1/2 = 1 + params u i := by
    unfold kappa params
    ring
  have b (i : Fin n) : kappa u i - 1/2 = params u i := by
    unfold kappa params
    ring
  have c : (∑ i, kappa u i) + (n : ℝ)/2 = total (params u) := by
    simp [kappa,params,total,Finset.sum_add_distrib]
    ring
  unfold W weight mon normConst
  simp_rw [c,a,b]
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,mul_comm]

/-- The right hand side for n+1 masses. Both transition kernels run at 2t.
The double sum counts ordered pairs of distinct indices. -/
def display (u x y : Coord (n+1)) (t : ℝ) : ℝ :=
  Real.exp (-(n : ℝ)*t*(∑ j, |u j|) -
    t/2*(∑ j, ∑ k ∈ Finset.univ.erase j, (u j*u k + |u j*u k|))) *
    (∏ j, (x j / y j) ^ (|u j| / 2)) *
    (SimplexJacobi.transition (shapes u) x y (2*t) /
      SimplexJacobi.transition (shapes 0) x y (2*t)) *
    (W (kappa u) y / W (kappa 0) y)

theorem value_display {x y : Coord (n+1)} {t : ℝ} (hn : 0 < n)
    (hx : inside x) (hy : inside y) (ht : 0 < t) (u : Coord (n+1)) :
    value u t (x,y) = ↑(display u x y t) := by
  obtain ⟨P,Y,A,h,_,_⟩ := realization (by omega) hx ht
  obtain ⟨Q,hQ,_⟩ := h.2 u
  rw [value_eq u t hx hy, ← Bridge.formula_eq hQ h.1 (by omega) hx hy ht,
    formula, Spectral.expansion hQ (by omega) hx.simplex hy.simplex ht,
    Spectral.expansion h.1 (by omega) hx.simplex hy.simplex ht, display,
    matrix_time u hn hx.simplex hy.simplex ht, matrix_time 0 hn hx.simplex hy.simplex ht,
    weight_eq,weight_eq]
  congr 6
  simp only [rate,crossTerm,Nat.cast_add,Nat.cast_one]
  ring

open Area
open scoped NNReal FlagAreas.Normal Matrix.Norms.Operator

/-- Theorem of §4.3. The displayed expression is the unique continuous
interior version of the conditional characteristic function. -/
theorem conditional_transform {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin (n+1)} {w : FullFlag (n+1)}
    {X : ℝ → Ω → FullFlag (n+1)} {A : ℝ → Ω → State (n+1)} {t : ℝ}
    (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω = w) (hw : w ∈ Normal.interior r)
    (hs : AllSums P r (flagCoordinates X r) A) (ht : 0 < t) (u : Coord (n+1)) :
    let x := w.weights r
    let Y := flagWeights X r t
    let version := fun f : Coord (n+1) → ℂ => Measurable f ∧
      ContinuousOn f {y | inside y} ∧
      (P[fun ω => phase u (A t ω) | given Y] =ᵐ[P] fun ω => f (Y ω))
    (∃ f, version f) ∧ ∀ f, version f → ∀ y, inside y → f y = ↑(display u x y t) := by
  obtain ⟨hc,he,_,h⟩ := prescribed (by omega) p hi hw hs ht u
  refine ⟨⟨_,(value_meas (by omega) u ht).comp (measurable_const.prodMk measurable_id),hc,he⟩,?_⟩
  intro f hf y hy
  have hx : inside (w.weights r) := by
    obtain ⟨V,rfl⟩ := flag_surjective w
    rw [flag_weights]
    exact ⟨Geometry.weight_pos V r ((Normal.in_chart V r).mp hw),weights_sum V r⟩
  exact (h f hf.1 hf.2.1 hf.2.2 hy).trans (value_display hn hx hy ht u)

end FlagAreas.TwoPoint
