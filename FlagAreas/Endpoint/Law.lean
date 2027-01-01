module

public import FlagAreas.Endpoint.Conditional

/-! Characterization of the shifted Jacobi endpoint probabilities by moments. -/

open Filter Topology MeasureTheory Set Complex

@[expose] public noncomputable section

namespace FlagAreas.Endpoint

variable {n : ℕ} {u x : Coord n} {t : ℝ}

def moments (Q : ℝ → ProbabilityMeasure (Coord n)) (k : Index n) (s : ℝ) : ℂ :=
  ↑(∫ y, power k y ∂(Q s : Measure (Coord n)))

/-- Time is measured in matrix units, hence twice this time for Jacobi. -/
structure JacobiLaw (u x : Coord n) (Q : ℝ → ProbabilityMeasure (Coord n)) : Prop where
  support : ∀ t, 0 ≤ t → ∀ᵐ y ∂(Q t : Measure (Coord n)), Simplex y
  recurrence : Jacobi u x (moments Q)

variable {Q R : ℝ → ProbabilityMeasure (Coord n)}

theorem JacobiLaw.unique (h : JacobiLaw u x Q) (g : JacobiLaw u x R) (ht : 0 ≤ t) :
    Q t = R t := by
  let Z (_ : Coord n) : ℂ := 1
  have he (k : Index n) : weighted (Q t) id Z (power k) = weighted (R t) id Z (power k) := by
    have H := h.recurrence.system.unique g.recurrence.system
      (fun l => by rw [h.recurrence.start,g.recurrence.start]) k t ht
    simpa [weighted,Z,integral_complex_ofReal,moments] using H
  have F := weighted_functional measurable_id (P := (Q t : Measure (Coord n)))
    (h.support t ht) (integrable_const (1:ℂ))
  have G := weighted_functional measurable_id (P := (R t : Measure (Coord n)))
    (g.support t ht) (integrable_const (1:ℂ))
  apply Subtype.ext
  apply Measure.ext
  intro s hs
  have E := F.ext_event G he hs
  rw [weighted_event measurable_id hs,weighted_event measurable_id hs] at E
  have H : (Q t : Measure (Coord n)).real s = (R t : Measure (Coord n)).real s := by
    simpa using E
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (Q t : Measure (Coord n)) s)
    (measure_ne_top (R t : Measure (Coord n)) s)).mp H

theorem simplex_meas : MeasurableSet {y : Coord n | Simplex y} := by
  simp only [Simplex,ofPred_and,ofPred_forall]
  exact (MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Icc).inter
    (measurableSet_eq_fun (by fun_prop) measurable_const)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {a : State n} {b : ℝ}

theorem tilted_moment (p : InteriorPaths P Y A) (ht : 0 ≤ t)
    (hq : (Q t : Measure (Coord n)) ≪ P.map (Y t))
    (he : ∀ s : Set (Coord n), MeasurableSet s →
      (∫ ω in Y t ⁻¹' s, tilt Y A u x a b t ω ∂P) = ↑((Q t : Measure (Coord n)).real s))
    (k : Index n) :
    moments Q k t = moment P Y A u k t * factor u x a b t := by
  rw [← weighted_power p ht]
  symm
  apply weighted_integral (Measurable.of_eval (p.radial t)) (tilt_integrable p ht) hq he
    (show Measurable (power k) by unfold power; fun_prop)
  apply ((integrable_mixed u k p t ht).mul_const (factor u x a b t)).congr
  filter_upwards [p.paths] with ω h
  rw [mixed_eq u k _ (fun j => (h.2.2 t ht j).1)]
  change _ = ↑(power k (Y t ω)) * (mode u (Y t ω) (A t ω) * factor u x a b t)
  ring


theorem Jacobi.congr {M N : Index n → ℝ → ℂ} (h : Jacobi u x M)
    (he : ∀ t, 0 ≤ t → ∀ k, N k t = M k t) : Jacobi u x N := by
  constructor
  · intro k s hs
    have e : rhs u 0 N k s = rhs u 0 M k s := by simp only [rhs,he s hs]
    rw [e]
    exact (h.system k s hs).congr (fun t ht => he t ht k) (he s hs k)
  · intro k
    rw [he 0 le_rfl,h.start]

theorem exists_law (p : InteriorPaths P Y A)
    (sum : ∀ t, 0 ≤ t → ∀ᵐ ω ∂P, ∑ j, Y t ω j = 1)
    (H : System u b (moment P Y A u)) (hx : ∀ j, 0 < x j)
    (init : ∀ᵐ ω ∂P, Y 0 ω = x ∧ A 0 ω = a) :
    ∃ Q : ℝ → ProbabilityMeasure (Coord n), JacobiLaw u x Q ∧
      ∀ t, 0 ≤ t → (Q t : Measure (Coord n)) ≪ P.map (Y t) ∧
        ∀ s : Set (Coord n), MeasurableSet s →
          (∫ ω in Y t ⁻¹' s, tilt Y A u x a b t ω ∂P) =
            ↑((Q t : Measure (Coord n)).real s) := by
  choose F hf using fun t ht => tilted_probability p ht (sum t ht) H hx init
  let Q (s : ℝ) := F (max 0 s) (le_max_left _ _)
  have he (s : ℝ) (hs : 0 ≤ s) : (Q s : Measure (Coord n)) ≪ P.map (Y s) ∧
      ∀ S : Set (Coord n), MeasurableSet S →
        (∫ ω in Y s ⁻¹' S, tilt Y A u x a b s ω ∂P) = ↑((Q s : Measure (Coord n)).real S) := by
    simpa [Q,max_eq_right hs] using hf s hs
  refine ⟨Q,⟨?_,(normalized H hx init).congr
    (fun s hs => tilted_moment p hs (he s hs).1 (he s hs).2)⟩,he⟩
  intro s hs
  apply (he s hs).1.ae_le
  apply (ae_map_iff (Measurable.of_eval (p.radial s)).aemeasurable simplex_meas).mpr
  filter_upwards [p.paths,sum s hs] with ω h hsum
  exact ⟨fun j => ⟨(h.2.2 s hs j).1.le,(h.2.2 s hs j).2⟩,hsum⟩


theorem JacobiLaw.conditional (h : JacobiLaw u x Q) (p : InteriorPaths P Y A)
    (sum : ∀ t, 0 ≤ t → ∀ᵐ ω ∂P, ∑ j, Y t ω j = 1)
    (H : System u b (moment P Y A u)) (hx : ∀ j, 0 < x j)
    (init : ∀ᵐ ω ∂P, Y 0 ω = x ∧ A 0 ω = a) (ht : 0 ≤ t) :
    (Q t : Measure (Coord n)) ≪ P.map (Y t) ∧
    P[fun ω => phase u (A t ω) | given (Y t)] =ᵐ[P]
      fun ω => transform u x a b t (Q t) (P.map (Y t)) (Y t ω) := by
  obtain ⟨R,g,he⟩ := exists_law p sum H hx init
  rw [h.unique g ht]
  exact ⟨(he t ht).1,conditional_transform p ht (he t ht).1 (he t ht).2⟩

open Geometry
open scoped NNReal Matrix.Norms.Operator

variable {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n}
    {r : Fin n} {D : Directions n} {B : Cov n}

/-- Finite-time conditional transform for a unitary matrix solution. -/
theorem matrix_conditional (problem : MatrixProblem D P ℱ U)
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r))
    (hn : 2 ≤ n) (hv : InChart V r) (p : ContinuousFrame P ℱ U) (init : ∀ᵐ ω ∂P, U 0 ω = V)
    (u : Coord n) :
    let Y := massPath (rowPath U r)
    ∃ Q : ℝ → ProbabilityMeasure (Coord n), JacobiLaw u (weights V r) Q ∧
      ∀ t, 0 ≤ t → (Q t : Measure (Coord n)) ≪ P.map (Y t) ∧
        P[fun ω => phase u (wind (rowPath U r) t ω) | given (Y t)] =ᵐ[P]
          fun ω => transform u (weights V r) 0 (rate u + quadratic B u) t
            (Q t) (P.map (Y t)) (Y t ω) := by
  let Y := massPath (rowPath U r)
  have hp := problem.interior h hn hv p init
  have H := system_of_matrix problem h hn hv p init u
  have sum (s : ℝ) (_ : 0 ≤ s) : ∀ᵐ ω ∂P, ∑ j, Y s ω j = 1 :=
    .of_forall fun ω => weights_sum (U s ω) r
  have hi : ∀ᵐ ω ∂P, Y 0 ω = weights V r ∧ wind (rowPath U r) 0 ω = 0 :=
    init.mono fun ω hω => ⟨by unfold Y; rw [massPath, rowPath, hω]; rfl, wind_zero _ _⟩
  obtain ⟨Q,hQ,_⟩ := exists_law hp sum H (weight_pos V r hv) hi
  exact ⟨Q,hQ,fun _ ht => hQ.conditional hp sum H (weight_pos V r hv) hi ht⟩

end FlagAreas.Endpoint
