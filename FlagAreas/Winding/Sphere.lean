module

public import FlagAreas.Winding.Bound
public import FlagAreas.Berger.Sphere

/-! The path-conditioned winding law and the endpoint bound in §5. -/

open Filter Topology MeasureTheory Set FlagAreas.Endpoint FlagAreas.Dirichlet
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Winding

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Coord n} {Z : Ω → State n} {x y : Coord n} {t b ε : ℝ}
    {ℱ : Filtration ℝ≥0 m} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n} {T : ℝ≥0}
    {F : State n → Coord n → ℂ}

open Geometry Gaussian

variable [IsProbabilityMeasure P]

variable {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}

theorem conditional (p : Berger.Model b P ℱ U) (hn : 2 ≤ n) (hv : InChart V r)
    (init : ∀ᵐ ω ∂P, U 0 ω = V) :
    Gaussian.Conditional (berger b) P (massPath (rowPath U r)) (wind (rowPath U r)) := by
  apply (p.charts hn hv init).formula.conditional (masses_obs p.cont r)
    (fun T => (p.interior hn hv init).angle T)
  intro i j
  simp [berger,eq_comm]

def Exact (b t : ℝ) (x : Coord n) (R : ℝ → ProbabilityMeasure (Coord n))
    (F : State n → Coord n → ℂ) : Prop :=
  JacobiLaw 0 x R ∧ ∀ u : State n, ∃ Q : ℝ → ProbabilityMeasure (Coord n),
    JacobiLaw u x Q ∧ ∀ y, F u y =
      ↑(formula u x (rate u + Berger.correction b u) t Q R y)

structure Estimate (P : Measure Ω) (X : Ω → Coord n) (Z : Ω → State n)
    (F : State n → Coord n → ℂ) (b t : ℝ) : Prop extends Transform P X Z F where
  bound : ∀ u y, inside y → ‖F u y‖ ≤ envelope b t u

theorem estimate (p : Berger.Model b P ℱ U) (hn : 2 ≤ n) (hv : InChart V r)
    (init : ∀ᵐ ω ∂P, U 0 ω = V) (ht : 0 < T) :
    let Y := massPath (rowPath U r)
    let A := wind (rowPath U r)
    ∃ F, Exact b T (weights V r) (marginal P Y) F ∧ Estimate P (Y T) (A T) F b T := by
  let Y := massPath (rowPath U r)
  let A := wind (rowPath U r)
  have h := p.transform hn hv init
  have i := p.interior hn hv init
  have hx : inside (weights V r) := ⟨Geometry.weight_pos V r hv,weights_sum V r⟩
  have hy : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → inside (Y t ω) := by
    filter_upwards [i.paths] with ω hw t h'
    exact ⟨fun j => (hw.2.2 t h' j).1,weights_sum (U t ω) r⟩
  choose Q hQ he using h.2
  let F (u : State n) (y : Coord n) : ℂ :=
    ↑(formula u (weights V r) (rate u + Berger.correction b u) T (Q u) (marginal P Y) y)
  have hm : Measurable (Y T) := Measurable.of_eval (i.radial T)
  have f : Transform P (Y T) (A T) F := by
    refine ⟨hm,i.angle T,hy.mono (fun _ hw => hw T T.val_nonneg),?_,
      fun u => Complex.continuous_ofReal.comp_continuousOn (he u T ht).1,
      fun u => (he u T ht).2⟩
    intro y h' ε hε
    have H := ball_pos h.1 (by omega) hx.simplex (t := T) ht h'.simplex hε
    change 0 < (P.map (Y T)).real (Metric.ball y ε) at H
    rwa [measureReal_def,Measure.map_apply hm measurableSet_ball] at H
  exact ⟨F,⟨h.1,fun u => ⟨Q u,hQ u,fun _ => rfl⟩⟩,
    ⟨f,fun u _ h' => endpoint_bound i (masses_obs p.cont r) hy
      (p.charts hn hv init).formula f u h'⟩⟩

end FlagAreas.Winding
