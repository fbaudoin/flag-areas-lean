module

public import FlagAreas.Driver.Matrix
public import FlagAreas.Construction.Solution
public import FlagAreas.Projection

/-! Weak solutions from every deterministic frame and the projected unitary equation. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

open Construction

theorem exists_solution [NeZero n] (V : Frame n)
    (hD : ∀ i j, Skew (D i j)) (hd : Diagonal D c) (ha : Correction D a) :
    ∃ (P : ProbabilityMeasure (Sample n)) (Y : ℝ → Sample n → Frame n)
      (B : Noise n (Sample n)), (∀ᵐ ω ∂(P : Measure _), Y 0 ω = V) ∧
      MatrixProblem D (P : Measure (Sample n)) (history (P : Measure (Sample n))) Y ∧
      Solution (P : Measure (Sample n)) (history (P : Measure (Sample n))) Y B c a := by
  obtain ⟨P,Y,p,h0,h⟩ := matrix_solution V hD
  obtain ⟨B,hB⟩ := solve p h hD hd ha
  exact ⟨P,Y,B,h0,h,hB⟩

theorem projected {r : Fin n} {V : Frame n} (hn : 2 ≤ n) (hv : InChart V r) :
    ∃ (P : ProbabilityMeasure (Sample n))
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Sample n)))
      (Y : ℝ → Sample n → Frame n) (B : Noise n (Sample n)),
      (∀ᵐ ω ∂(P : Measure _), Y 0 ω = V) ∧
      Solution P ℱ Y B 1 n ∧ MatrixProblem direction P ℱ Y ∧
      FlagDiffusion P ℱ r (projection Y) ∧
      ∃ A : ℝ → Sample n → State n, (∀ t, Measurable (A t)) ∧
        AllSums P r (flagCoordinates (projection Y) r) A ∧
        Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨P,Y,B,h0,h,hB⟩ := exists_solution V direction_skew (full_diagonal n) (full_correction n)
  exact ⟨P,_,Y,B,h0,hB,h,projected_flag_theorem hn hv P hB.continuous h0 (.inl h)⟩

end FlagAreas.Driver
