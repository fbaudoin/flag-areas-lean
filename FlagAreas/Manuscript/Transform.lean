module

public import FlagAreas.Manuscript.Area
public import FlagAreas.TwoPoint.Masses
public import FlagAreas.Reduced.Heat

/-! Section 4.3 with the last barycentric coordinate omitted in both densities. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area
open FlagAreas.Dirichlet FlagAreas.Endpoint FlagAreas.JacobiProcess
open scoped NNReal Matrix.Norms.Operator FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Manuscript

variable {n : ℕ} {u x y : Coord (n+1)} {t : ℝ}

theorem reduced_weight (u : Coord (n+1)) (hy : inside y) :
    Reduced.weight (shapes u) (Reduced.drop y) = TwoPoint.W (TwoPoint.kappa u) y := by
  rw [← TwoPoint.weight_eq,Reduced.weight,Reduced.constant,Reduced.lift_drop hy.2,
    sum_shapes,Dirichlet.weight,normConst]
  have e : Reduced.exponents (shapes u) = params u := by
    funext j
    simp [Reduced.exponents,shapes,params]
  rw [e]
  change (Real.Gamma (total (params u)) / (∏ i, Real.Gamma (1 + |u i|))) * _ = _
  unfold params
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,mul_comm]

/-- The right hand side of the theorem with n+1 masses. Each heat kernel
and each weight takes n free coordinates. Shapes are κ + 1/2. -/
def transform (u x y : Coord (n+1)) (t : ℝ) :=
  let q := fun v => Reduced.heat (shapes v) (Reduced.drop x) (Reduced.drop y) (2*t)
  let W := fun v => Reduced.weight (shapes v) (Reduced.drop y)
  Real.exp (-(n : ℝ)*t*(∑ j, |u j|) -
    t/2*(∑ j, ∑ k ∈ Finset.univ.erase j, (u j*u k + |u j*u k|))) *
    (∏ j, (x j / y j) ^ (|u j| / 2)) * (q u / q 0) * (W u / W 0)

theorem transform_eq (hx : inside x) (hy : inside y) (u : Coord (n+1)) (t : ℝ) :
    transform u x y t = TwoPoint.display u x y t := by
  simp only [transform,TwoPoint.display,reduced_weight _ hy,Reduced.heat,
    Reduced.lift_drop hx.2,Reduced.lift_drop hy.2]

theorem factors_pos (hx : inside x) (hy : inside y) (ht : 0 < t) (u : Coord (n+1)) :
    0 < Reduced.heat (shapes u) (Reduced.drop x) (Reduced.drop y) (2*t) ∧
    0 < Reduced.weight (shapes u) (Reduced.drop y) := by
  rw [Reduced.heat,Reduced.lift_drop hx.2,Reduced.lift_drop hy.2]
  refine ⟨SimplexJacobi.transition_pos _ hx.simplex hy.simplex (by positivity),
    Reduced.weight_pos _ ((Reduced.mem_region _).mpr ?_)⟩
  rwa [Reduced.lift_drop hy.2]

theorem transform_bounds (hn : 0 < n) (hx : inside x) (hy : inside y)
    (ht : 0 < t) (u : Coord (n+1)) : 0 < transform u x y t ∧ transform u x y t ≤ 1 := by
  have H := TwoPoint.value_bound (by omega) u ht (x,y)
  rw [TwoPoint.value_display hn hx hy ht u,← transform_eq hx hy,Complex.norm_real,
    Real.norm_eq_abs] at H
  refine ⟨?_,(le_abs_self _).trans H⟩
  have h := factors_pos hx hy ht u
  have g := factors_pos hx hy ht 0
  exact mul_pos (mul_pos (mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ =>
    Real.rpow_pos_of_pos (div_pos (hx.1 i) (hy.1 i)) _)) (div_pos h.1 g.1)) (div_pos h.2 g.2)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin (n+1)}
    {X : ℝ → Ω → FullFlag (n+1)} {A : ℝ → Ω → State (n+1)}

/-- Line 782. A continuous interior version exists, and every such version
has the displayed value at every interior endpoint. -/
theorem conditional_transform (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
    (hx : inside x) (hi : ∀ᵐ ω ∂P, (X 0 ω).weights r = x)
    (h : AreaLimit P r X A (1/2)) (ht : 0 < t) (u : Coord (n+1)) :
    let Y := flagWeights X r t
    let version := fun f : Coord (n+1) → ℂ => Measurable f ∧
      ContinuousOn f {y | inside y} ∧
      (P[fun ω => phase u (A t ω) | given Y] =ᵐ[P] fun ω => f (Y ω))
    (∃ f, version f) ∧ ∀ f, version f → ∀ y, inside y →
      f y = ↑(transform u x y t) ∧ 0 < transform u x y t ∧ transform u x y t ≤ 1 := by
  have s := (area_iff hn p (SkewProduct.interior_of_masses hx.1 hi) _).mp h
  obtain ⟨v,e⟩ := TwoPoint.mass_transform hn p hx hi s ht u
  exact ⟨v,fun f hf y hy =>
    ⟨(e f hf y hy).trans (congrArg Complex.ofReal (transform_eq hx hy u t).symm),
      transform_bounds hn hx hy ht u⟩⟩

end FlagAreas.Manuscript
