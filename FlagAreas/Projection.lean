module

public import FlagAreas.Geometry.AffineExtension
public import FlagAreas.Area.Partitions

/-! A diffusion on nested flags, tested in the affine chart by the
explicit Wirtinger operator in §3. Its area is defined entirely by
the flag process. -/

open Filter Topology MeasureTheory Set Matrix
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}

def projection (U : ℝ → Ω → Frame n) (t : ℝ) (ω : Ω) : FullFlag n := flag (U t ω)

def coordinates (W : ℝ → Ω → FullFlag n) (r : Fin n) (t : ℝ) (ω : Ω) : AffineSpace n :=
  fun p => (W t ω).chart r p.1 p.2

omit m in
@[simp] theorem projected_coordinates (U : ℝ → Ω → Frame n) (r : Fin n) (t : ℝ) (ω : Ω) :
    coordinates (projection U) r t ω = ratios r (U t ω) := by
  funext p
  simp [coordinates, projection, ratios, chart]

/-- Affine martingale problem on the open flag chart.
The pivot coordinates stay equal to one. -/
structure FlagDiffusion (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (r : Fin n)
    (W : ℝ → Ω → FullFlag n) : Prop where
  interior : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ∀ j, 0 < (W t ω).weights r j
  adapted : ∀ t : ℝ≥0, Measurable[ℱ t] (coordinates W r t)
  paths : ∀ᵐ ω ∂P, ContinuousOn (fun t => coordinates W r t ω) (Ici 0)
  test : ∀ f : AffineSpace n → ℂ, ContDiff ℝ 2 f → HasCompactSupport f →
    LocalTest P ℱ (fun t ω => f (coordinates W r t ω))
      (fun t ω => affineGenerator r f (coordinates W r t ω))

theorem MatrixProblem.project {D : Directions n} (problem : MatrixProblem D P ℱ U)
    (p : ContinuousFrame P ℱ U) (hc : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → InChart (U t ω) r)
    (hd : ∀ i j, Skew (D i j))
    (hop : ∀ X : Frame n, InChart X r → ∀ f : AffineSpace n → ℂ, ContDiff ℝ 2 f →
      matrixOperator D (fun M => f (ratios r M)) X = affineGenerator r f (ratios r X)) :
    FlagDiffusion P ℱ r (projection U) := by
  constructor
  · filter_upwards [hc] with ω hω t ht j
    rw [projection, flag_weights]
    exact weight_pos _ _ (hω t ht) j
  · intro t
    have he := p.entry t
    let _ := ℱ t
    apply Measurable.of_eval
    intro i
    simp only [projected_coordinates, ratios]
    exact (he i.1 i.2).div (he r i.2)
  · filter_upwards [hc,p.paths] with ω hω hp
    simp only [projected_coordinates]
    exact ContinuousOn.comp (f := fun t => (U t ω : Mat n))
      (g := ratios r) (s := Ici 0) (t := {M | pivotProduct r M ≠ 0})
      (fun _ hx => (ratios_smooth r hx).continuousAt.continuousWithinAt)
      (continuous_subtypeVal.comp_continuousOn hp)
      (fun t ht => (pivotProduct_ne r _).mpr (hω t ht))
  · intro f hf hs
    obtain ⟨F,hF,he⟩ := affine_extension r hf hs
    apply (problem F hF).congr
    filter_upwards [hc] with ω hω t ht
    rw [projected_coordinates, he _ (hω t ht), operator_on_chart r (G := fun M => f (ratios r M)) he hd (hω t ht),
      hop _ (hω t ht) f hf]
    exact ⟨rfl,rfl⟩

theorem unitary_projection [IsProbabilityMeasure P] (hn : 2 ≤ n) (hv : InChart V r)
    (p : ContinuousFrame P ℱ U) (init : ∀ᵐ ω ∂P, U 0 ω = V)
    (problem : MatrixProblem direction P ℱ U) :
    FlagDiffusion P ℱ r (projection U) :=
  problem.project p (problem.nonexit (fun X => unitary_data X r) hn hv p.paths init)
    direction_skew (fun X h _ hf => unitary_affine_generator X r h hf.contDiffAt)

theorem horizontal_projection [IsProbabilityMeasure P] (hn : 2 ≤ n) (hv : InChart V r)
    (p : ContinuousFrame P ℱ U) (init : ∀ᵐ ω ∂P, U 0 ω = V)
    (problem : MatrixProblem horizontalDir P ℱ U) :
    FlagDiffusion P ℱ r (projection U) :=
  problem.project p (problem.nonexit (fun X => horizontal_data X r) hn hv p.paths init)
    horizontalDir_skew (fun X h _ hf => horizontal_affine_generator X r h hf.contDiffAt)

end FlagAreas.Geometry

namespace FlagAreas

open Geometry Area

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}

/-- From one continuous frame satisfying either matrix martingale problem
we obtain the affine flag diffusion, an area defined solely by its flags,
and the limiting product of centered Cauchy laws of scale n−1. -/
theorem projected_flag_theorem (hn : 2 ≤ n) (hv : InChart V r)
    (P : ProbabilityMeasure Ω) (p : ContinuousFrame P ℱ U)
    (init : ∀ᵐ ω ∂(P : Measure Ω), U 0 ω = V)
    (problem : MatrixProblem direction P ℱ U ∨ MatrixProblem horizontalDir P ℱ U) :
    FlagDiffusion P ℱ r (projection U) ∧
    ∃ A : ℝ → Ω → State n, (∀ t, Measurable (A t)) ∧
      AllSums P r (flagCoordinates (projection U) r) A ∧
      Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  rcases problem with full | horiz
  · exact ⟨unitary_projection hn hv p init full, unitary_partition_limit hn hv P p init full⟩
  · refine ⟨horizontal_projection hn hv p init horiz, wind (rowPath U r), ?_,
      horizontal_partition_limit hn hv P p init horiz⟩
    exact fun t => wind_measurable t (fun s _ i => entries p s r i)

end FlagAreas
