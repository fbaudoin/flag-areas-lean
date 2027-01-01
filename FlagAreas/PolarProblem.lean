module

public import FlagAreas.Geometry.FrameData
public import FlagAreas.EdgeProblem
public import FlagAreas.Winding

/-! Limit theorems assuming the polar Itô tests for a complex row. -/

open MeasureTheory Set Filter Topology
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ}

theorem polar_radial (B : Cov n) (z : Row n) (g : Coord n → ℂ) (a : Coord n) :
    ((rowModel B z).polar z).apply (fun y _ => g y) (masses z) a =
      jointGenerator (fun y _ => g y) (masses z) a := by
  rw [← jointData_apply, Characteristics.apply, Characteristics.apply, model_radial,
    model_rr, model_ra, model_angle]
  simp [D, jointData]

theorem polar_apply (B : Cov n) (z : Row n) (hz : ∀ i, 0 < masses z i)
    (f : Coord n → Coord n → ℂ) (a : Coord n) :
    ((rowModel B z).polar z).apply f (masses z) a =
      angularGenerator B f (masses z) a := by
  rw [angularGenerator, ← jointData_apply, Characteristics.apply, Characteristics.apply,
    model_radial, model_rr, model_ra, model_angle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [model_aa B z hz]
  simp [jointData]
  ring

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {Z : ℝ → Ω → Row n} {A : ℝ → Ω → State n} {B : Cov n}

def massPath (Z : ℝ → Ω → Row n) (t : ℝ) (ω : Ω) : Coord n := masses (Z t ω)

abbrev PolarProblem (B : Cov n) (P : Measure Ω) (ℱ : Filtration ℝ≥0 m)
    (Z : ℝ → Ω → Row n) (A : ℝ → Ω → State n) :=
  DataProblem (fun t ω => (rowModel B (Z t ω)).polar (Z t ω)) P ℱ (massPath Z) A

theorem PolarProblem.interior [IsProbabilityMeasure P] (problem : PolarProblem B P ℱ Z A)
    (hn : 2 ≤ n) {x : Coord n} (hx : ∀ j, 0 < x j)
    (init : ∀ᵐ ω ∂P, massPath Z 0 ω = x) (p : ClosedPaths P (massPath Z) A) :
    InteriorPaths P (massPath Z) A := by
  refine p.interior_of_barrier (ℱ := ℱ) hn hx init ?_
  intro j δ hδ
  apply LocalTest.of_complex
  apply (problem (fun y _ => (barrier δ (y j) : ℂ)) (barrier_smooth j hδ)).congr
  exact ae_of_all _ fun ω t _ => ⟨rfl, by rw [massPath, polar_radial, jointGenerator_radial]⟩

theorem PolarProblem.angular (problem : PolarProblem B P ℱ Z A)
    (p : InteriorPaths P (massPath Z) A) : AngularProblem B P ℱ (massPath Z) A := by
  intro f hf
  apply (problem f hf).congr
  filter_upwards [p.paths] with ω hω
  intro t ht
  exact ⟨rfl, polar_apply B (Z t ω) (fun i => (hω.2.2 t ht i).1) f _⟩

theorem polar_limit (hn : 2 ≤ n) {x : Coord n} {a : State n} (hx : ∀ j, 0 < x j)
    (P : ProbabilityMeasure Ω) (p : ClosedPaths P (massPath Z) A)
    (init : ∀ᵐ ω ∂(P : Measure Ω), massPath Z 0 ω = x ∧ A 0 ω = a)
    (problem : PolarProblem B P ℱ Z A) :
    Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) :=
  angular_limit hn hx P p init
    (problem.angular (problem.interior hn hx (init.mono fun _ h => h.1) p))

end FlagAreas.Geometry
