module

public import FlagAreas.Berger.Process
public import FlagAreas.Simplex.Formula
public import FlagAreas.Construction.Solution

/-! Conditional transforms and long-time winding laws for all phase speeds. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}

open Endpoint Dirichlet Construction
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n}
    {r : Fin n} {b : ℝ} {f : Test n}

variable [IsProbabilityMeasure P]

theorem Model.equations (p : Model b P ℱ U) (hn : 2 ≤ n) (hv : InChart V r)
    (init : ∀ᵐ ω ∂P, U 0 ω = V) :
    AngularEquations (berger b) P (massPath (rowPath U r)) (wind (rowPath U r)) := by
  have hp := p.interior hn hv init
  constructor
  · intro j k t ht
    let g (y : ℝ) := (1 - y)^(k+1)
    have hg : ContDiff ℝ 2 g := by unfold g; fun_prop
    have H := p.radial r j g (fun M => (g (masses (M r) j) : ℂ))
      (Complex.ofRealCLM.contDiff.comp (hg.comp
        ((show ContDiff ℝ 2 (fun y : Coord n => y j) by fun_prop).comp
          (masses_smooth.comp (row_smooth r))))) (fun _ => rfl)
      (fun X => Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hg.contDiffAt.comp _
        (show ContDiffAt ℝ 2 (fun z : Coord n × Coord n => z.1 j) (weights X r, 0)
          by fun_prop)))
    exact (H.dynkin (hp.power_test _ j k) t ht.le).hasDerivAt (Ici_mem_nhds ht)
  · intro v
    exact p.dynkin hn hv init (mode_smooth v) (hp.eigen_test v _ _ (angular_mode _ v))

theorem Model.system (p : Model b P ℱ U) (hn : 2 ≤ n) (hv : InChart V r)
    (init : ∀ᵐ ω ∂P, U 0 ω = V) (u : Coord n) :
    System u (rate u + quadratic (berger b) u)
      (moment P (massPath (rowPath U r)) (wind (rowPath U r)) u) := by
  have hp := p.interior hn hv init
  intro k t ht
  rw [← integral_generator u k hp _ t ht]
  exact p.dynkin hn hv init (mixed_smooth u k) (bounded u k hp _) t ht

def correction (b : ℝ) (u : Coord n) : ℝ :=
  (∑ j, u j ^ 2) + (b ^ 2 - 2) / 2 * (∑ j, u j) ^ 2

def Transform (b : ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (x : Coord n)
    (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) : Prop :=
  let R := marginal P Y
  JacobiLaw 0 x R ∧
  ∀ u : Coord n, ∃ Q : ℝ → ProbabilityMeasure (Coord n), JacobiLaw u x Q ∧
    ∀ t, 0 < t →
      ContinuousOn (formula u x (rate u + correction b u) t Q R) {y | inside y} ∧
      P[fun ω => phase u (A t ω) | given (Y t)] =ᵐ[P]
        fun ω => ↑(formula u x (rate u + correction b u) t Q R (Y t ω))

theorem Model.transform (p : Model b P ℱ U) (hn : 2 ≤ n) (hv : InChart V r)
    (init : ∀ᵐ ω ∂P, U 0 ω = V) :
    Transform b P (weights V r) (massPath (rowPath U r)) (wind (rowPath U r)) := by
  let Y := massPath (rowPath U r)
  have hx : inside (weights V r) := ⟨Geometry.weight_pos V r hv, weights_sum V r⟩
  have hp := p.interior hn hv init
  have hi : ∀ᵐ ω ∂P, Y 0 ω = weights V r ∧ wind (rowPath U r) 0 ω = 0 :=
    init.mono fun ω hω => ⟨by unfold Y; rw [massPath,rowPath,hω]; rfl,wind_zero _ _⟩
  have sum (s : ℝ) (_ : 0 ≤ s) : ∀ᵐ ω ∂P, ∑ j, Y s ω j = 1 :=
    .of_forall fun ω => weights_sum (U s ω) r
  have H := p.system hn hv init 0
  rw [show rate (0 : Coord n) + quadratic (berger b) 0 = 0 by simp [rate,crossTerm,quadratic]] at H
  have g := radial_law hp sum H hx hi
  refine ⟨g,fun u => ?_⟩
  have E := p.system hn hv init u
  rw [quadratic_berger] at E
  obtain ⟨Q,hQ,_⟩ := exists_law hp sum E hx.1 hi
  refine ⟨Q,hQ,fun t ht => ⟨formula_cont hQ g (by omega) hx ht _,?_⟩⟩
  apply (hQ.conditional hp sum E hx.1 hi ht.le).2.trans
  exact ae_of_ae_map (Measurable.of_eval (hp.radial t)).aemeasurable
    (transform_eq hQ g (by omega) hx ht (rate u + correction b u))

omit [IsProbabilityMeasure P] in
theorem Model.limit (P : ProbabilityMeasure Ω) (p : Model b P ℱ U) (hn : 2 ≤ n) (hv : InChart V r)
    (init : ∀ᵐ ω ∂(P : Measure Ω), U 0 ω = V) :
    Tendsto (fun t => P.map (fun ω => t⁻¹ • wind (rowPath U r) t ω)) atTop (𝓝 (limitLaw n)) := by
  have hc := (p.cont.lift (p.nonexit hn hv init)).closed r
  refine angular_limit_of_equations hn (Geometry.weight_pos V r hv) P hc (a := 0) ?_
    (p.interior hn hv init) (p.equations hn hv init)
  exact init.mono fun ω hω => ⟨by rw [massPath,rowPath,hω]; rfl,wind_zero _ _⟩

end FlagAreas.Berger
