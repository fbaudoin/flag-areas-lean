module

public import FlagAreas.Simplex.Density
public import FlagAreas.Area.Main

/-! A continuous version of the conditional Fourier transform at fixed endpoints. -/

open Filter Topology MeasureTheory Set Real
open FlagAreas.Endpoint

@[expose] public noncomputable section

namespace FlagAreas.Dirichlet

variable {n : ℕ}

variable {u x y : Coord n} {Q R : ℝ → ProbabilityMeasure (Coord n)} {t : ℝ}

/-- The Jacobi kernels here are evaluated in matrix time, i.e. at Jacobi time 2t. -/
def formula (u x : Coord n) (b t : ℝ) (Q R : ℝ → ProbabilityMeasure (Coord n))
    (y : Coord n) : ℝ :=
  Real.exp (-b*t) * (∏ j, (x j / y j) ^ (|u j| / 2)) *
    (q u Q t y / q 0 R t y) * (weight u y / weight 0 y)

theorem weight_cont (u : Coord n) : ContinuousOn (weight u) {z | inside z} := by
  unfold weight mon
  apply ContinuousOn.div_const
  exact continuousOn_finsetProd _ fun j _ =>
    (continuous_apply j).continuousOn.rpow_const (fun z hz => Or.inl ((show inside z from hz).1 j).ne')

theorem formula_cont (h : JacobiLaw u x Q) (g : JacobiLaw 0 x R) (hn : 0 < n)
    (hx : inside x) (ht : 0 < t) (b : ℝ) :
    ContinuousOn (formula u x b t Q R) {z | inside z} := by
  have hs : {z : Coord n | inside z} ⊆ {z | Simplex z} := fun _ hz => inside.simplex hz
  have hc := ((q_cont h hn hx.simplex ht).mono hs).div ((q_cont g hn hx.simplex ht).mono hs)
    (fun z hz => (q_pos g hn hx.simplex ht (hs hz)).ne')
  have hw := (weight_cont u).div (weight_cont 0)
    (fun z hz => (weight_pos 0 hn hz).ne')
  refine ((continuousOn_const.mul ?_).mul hc).mul hw
  apply continuousOn_finsetProd
  intro j _
  apply (continuousOn_const.div (continuous_apply j).continuousOn
    (fun z hz => ((show inside z from hz).1 j).ne')).rpow_const
  exact fun z hz => Or.inl (div_pos (hx.1 j) ((show inside z from hz).1 j)).ne'

theorem formula_pos (h : JacobiLaw u x Q) (g : JacobiLaw 0 x R) (hn : 0 < n)
    (hx : inside x) (ht : 0 < t) (b : ℝ) (hy : inside y) : 0 < formula u x b t Q R y :=
  mul_pos (mul_pos (mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ =>
    Real.rpow_pos_of_pos (div_pos (hx.1 i) (hy.1 i)) _))
    (div_pos (q_pos h hn hx.simplex ht hy.simplex) (q_pos g hn hx.simplex ht hy.simplex)))
    (div_pos (weight_pos u hn hy) (weight_pos 0 hn hy))

theorem transform_eq (h : JacobiLaw u x Q) (g : JacobiLaw 0 x R) (hn : 0 < n)
    (hx : inside x) (ht : 0 < t) (b : ℝ) :
    transform u x 0 b t (Q t) (R t) =ᵐ[(R t : Measure (Coord n))]
      fun z => ↑(formula u x b t Q R z) := by
  filter_upwards [density_ratio h g hn hx.simplex ht,law_inside g hn hx.simplex ht] with z he hz
  have E : (∏ j, (x j / z j) ^ (|u j| / 2)) = radialWeight u x / radialWeight u z := by
    simp_rw [fun j => Real.div_rpow (hx.1 j).le (hz.1 j).le (z := |u j| / 2)]
    rw [Finset.prod_div_distrib]; rfl
  have hm : mode u x (0 : State n) = ↑(radialWeight u x) := by
    rw [mode_eq _ _ _ hx.1]
    simp [radialWeight]
  rw [transform,he,hm,formula,E,pdf,pdf]
  push_cast
  ring


variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}

def marginal (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℝ → Ω → Coord n)
    (s : ℝ) : ProbabilityMeasure (Coord n) := ⟨P.map (Y s),inferInstance⟩

theorem radial_law (p : InteriorPaths P Y A)
    (sum : ∀ s, 0 ≤ s → ∀ᵐ ω ∂P, ∑ j, Y s ω j = 1)
    (H : System 0 0 (moment P Y A 0)) (hx : inside x)
    (init : ∀ᵐ ω ∂P, Y 0 ω = x ∧ A 0 ω = 0) : JacobiLaw 0 x (marginal P Y) := by
  constructor
  · intro s hs
    apply (ae_map_iff (Measurable.of_eval (p.radial s)).aemeasurable simplex_meas).mpr
    filter_upwards [p.paths,sum s hs] with ω h hsum
    exact ⟨fun j => ⟨(h.2.2 s hs j).1.le,(h.2.2 s hs j).2⟩,hsum⟩
  · apply (normalized H hx.1 init).congr
    intro s hs k
    change (↑(∫ z, power k z ∂P.map (Y s)) : ℂ) = _
    have hm : Measurable (power k) := by unfold power; fun_prop
    rw [integral_map (Measurable.of_eval (p.radial s)).aemeasurable hm.aestronglyMeasurable,
      ← integral_complex_ofReal,moment,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [p.paths] with ω hw
    rw [mixed_eq _ _ _ (fun j => (hw.2.2 s hs j).1)]
    simp [factor,mode]

open Geometry
open scoped NNReal Matrix.Norms.Operator

variable {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n}
    {r : Fin n} {D : Directions n} {B : Cov n}

/-- Continuous version, using the shifted and unshifted Jacobi probabilities. -/
theorem matrix_formula (problem : MatrixProblem D P ℱ U)
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r))
    (hn : 2 ≤ n) (hv : InChart V r) (p : ContinuousFrame P ℱ U) (init : ∀ᵐ ω ∂P, U 0 ω = V)
    (u : Coord n) :
    let Y := massPath (rowPath U r)
    let R := marginal P Y
    JacobiLaw 0 (weights V r) R ∧
    ∃ Q : ℝ → ProbabilityMeasure (Coord n), JacobiLaw u (weights V r) Q ∧
      ∀ t, 0 < t →
        P[fun ω => phase u (wind (rowPath U r) t ω) | given (Y t)] =ᵐ[P]
          fun ω => ↑(formula u (weights V r) (rate u + quadratic B u) t Q R (Y t ω)) := by
  let Y := massPath (rowPath U r)
  have hx : inside (weights V r) := ⟨Geometry.weight_pos V r hv, weights_sum V r⟩
  have H := system_of_matrix problem h hn hv p init 0
  have e : rate (0 : Coord n) + quadratic B 0 = 0 := by simp [rate,crossTerm,quadratic]
  rw [e] at H
  have hp := problem.interior h hn hv p init
  have hR : JacobiLaw 0 (weights V r) (marginal P Y) :=
    radial_law hp (fun s _ => .of_forall fun ω => weights_sum (U s ω) r) H hx
      (init.mono fun ω hω => ⟨by unfold Y; rw [massPath,rowPath,hω]; rfl,wind_zero _ _⟩)
  obtain ⟨S,hS,he⟩ := matrix_conditional problem h hn hv p init u
  refine ⟨hR,S,hS,fun s hs => (he s hs.le).2.trans ?_⟩
  exact ae_of_ae_map (Measurable.of_eval (hp.radial s)).aemeasurable
    (transform_eq hS hR (by omega) hx hs (rate u + quadratic B u))

end FlagAreas.Dirichlet
