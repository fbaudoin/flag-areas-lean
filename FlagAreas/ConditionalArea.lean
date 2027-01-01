module

public import FlagAreas.Simplex.Formula
public import FlagAreas.FlagArea

/-! The finite-time conditional area theorem of §4.3 together with the limit of §4.4. -/

open Filter Topology MeasureTheory
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas

open Geometry Area Endpoint Dirichlet Construction PathArea

variable {n : ℕ} {r : Fin n} {Ω : Type*} [m : MeasurableSpace Ω]

def flagWeights (X : ℝ → Ω → FullFlag n) (r : Fin n) (s : ℝ) (ω : Ω) :=
  (X s ω).weights r

/-- For each frequency the conditional characteristic function admits the
displayed version on the relative interior. The two laws are characterized
uniquely by the Jacobi moment problem. -/
def ConditionalArea (P : Measure Ω) [IsProbabilityMeasure P] (x : Coord n)
    (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) : Prop :=
  let R := marginal P Y
  JacobiLaw 0 x R ∧
  ∀ u : Coord n, ∃ Q : ℝ → ProbabilityMeasure (Coord n), JacobiLaw u x Q ∧
    ∀ t, 0 < t →
      ContinuousOn (formula u x (rate u) t Q R) {y | inside y} ∧
      (∀ y, inside y → 0 < formula u x (rate u) t Q R y) ∧
      P[fun ω => phase u (A t ω) | given (Y t)] =ᵐ[P]
        fun ω => ↑(formula u x (rate u) t Q R (Y t ω))

theorem horizontal_conditional {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n}
    {V : Frame n} (hn : 2 ≤ n) (hv : InChart V r)
    (P : ProbabilityMeasure Ω) (p : ContinuousFrame P ℱ U)
    (init : ∀ᵐ ω ∂(P : Measure Ω), U 0 ω = V)
    (problem : MatrixProblem horizontalDir P ℱ U) {A : ℝ → Ω → State n}
    (area : IsArea P r (flagCoordinates (projection U) r) A) :
    ConditionalArea P (weights V r) (flagWeights (projection U) r) A := by
  have he : flagWeights (projection U) r = massPath (rowPath U r) := by
    funext s ω
    rw [flagWeights,projection,flag_weights]
    rfl
  rw [he]
  have hx : inside (weights V r) := ⟨Geometry.weight_pos V r hv, weights_sum V r⟩
  have hn' : 0 < n := by omega
  have H := matrix_formula problem (fun X => horizontal_data X r) hn hv p init
  refine ⟨(H 0).1,fun u => ?_⟩
  obtain ⟨g,Q,hQ,h⟩ := H u
  refine ⟨Q,hQ,fun t ht => ⟨formula_cont hQ g hn' hx ht _,
    fun _ hy => formula_pos hQ g hn' hx ht _ hy,?_⟩⟩
  have hw := area.unique (horizontal_partition_limit hn hv P p init problem).1.left ht.le
  have hh := h t ht
  rw [show quadratic 0 u = 0 by simp [quadratic],add_zero] at hh
  refine (condExp_congr_ae ?_).trans hh
  exact hw.mono fun ω hω => congrArg (phase u) hω

/-- One flag diffusion and one continuous adapted area process satisfy both
the finite-time conditional identity and the independent Cauchy limit. -/
theorem conditional_flag_area (hn : 2 ≤ n) (W : FullFlag n)
    (hw : ∀ j, 0 < W.weights r j) :
    ∃ (P : ProbabilityMeasure (Sample n))
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Sample n)))
      (X : ℝ → Sample n → FullFlag n) (A : ℝ → Sample n → State n),
      (∀ᵐ ω ∂(P : Measure _), X 0 ω = W) ∧ FlagDiffusion P ℱ r X ∧
      (∀ t, Measurable (A t)) ∧ (∀ t : ℝ≥0, Measurable[ℱ t] (A t)) ∧
      (∀ᵐ ω ∂(P : Measure _), Continuous (fun t => A t ω)) ∧
      AllSums P r (flagCoordinates X r) A ∧
      ConditionalArea P (W.weights r) (flagWeights X r) A ∧
      Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  obtain ⟨V,rfl⟩ := flag_surjective W
  have hv : InChart V r := by
    intro j h
    have H := hw j
    simp [flag_weights,weights,h] at H
  have : NeZero n := ⟨by omega⟩
  obtain ⟨P,U,p,i,hp⟩ := matrix_solution V horizontalDir_skew
  have hi : ∀ᵐ ω ∂(P : Measure (Sample n)), projection U 0 ω = flag V :=
    i.mono fun _ hx => congrArg flag hx
  obtain ⟨A,hm,ha,hc,hs,hl⟩ := continuous_area_limit hn hv P (Or.inr rfl) p hp hi
  refine ⟨P,_,projection U,A,hi,horizontal_projection hn hv p i hp,hm,ha,hc,hs,?_,hl⟩
  rw [flag_weights]
  exact horizontal_conditional hn hv P p i hp hs.left

end FlagAreas
