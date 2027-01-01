module

public import FlagAreas.Stratonovich.Correction
public import FlagAreas.Driver.Existence

/-! The matrix Stratonovich equation via symmetric endpoint sums. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Stratonovich

open Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

def symmetric (L : Mat n →L[ℝ] ℝ) (U : ℝ → Ω → Frame n) (B : Noise n Ω)
    (M : Mesh T) (N : ℕ) (x : Ω) :=
  ∑ i, ∑ j, ∑ k ∈ Finset.range (M.size N),
    ((field L i j (U (M.time N k) x) + field L i j (U (M.time N (k+1)) x))/2) *
      (B i j (M.time N (k+1)) x - B i j (M.time N k) x)

omit m in
theorem symmetric_eq (L : Mat n →L[ℝ] ℝ) (U : ℝ → Ω → Frame n) (B : Noise n Ω)
    (M : Mesh T) (N : ℕ) (x : Ω) :
    symmetric L U B M N x = itoSum (field L) U B M N x + (1/2)*correctionSum L U B M N x := by
  simp only [symmetric,itoSum,ito,correctionSum,bracket,applied,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

def Equation (P : Measure Ω) (U : ℝ → Ω → Frame n) (B : Noise n Ω) : Prop :=
  ∀ (L : Mat n →L[ℝ] ℝ) T, 0 ≤ T → ∀ M : Mesh T,
    TendstoInMeasure P (symmetric L U B M) atTop (fun x => L (U T x) - L (U 0 x))

theorem equation (b : Solution P ℱ U B c a) (hp : MatrixProblem D P ℱ U)
    (hd : ∀ i j, Skew (D i j)) (ha : Correction D a) : Equation P U B := by
  intro L T ht M
  have K := near (correction_close L b.recover b.continuous hp ht M).symm
    (cross_limit L b.continuous hp hd ha ht M)
  apply (Driver.add (b.equation L T ht M) (scalar K (1/2))).congr
  · exact fun N => .of_forall fun x => (symmetric_eq L U B M N x).symm
  filter_upwards with x
  simp only [timeIntegral,intervalIntegral.integral_const_mul]
  ring

theorem full (b : Solution P ℱ U B 1 n) (hp : MatrixProblem direction P ℱ U) :
    Equation P U B := equation b hp direction_skew (full_correction n)

theorem horizontal (b : Solution P ℱ U B (off n) (n-1 : ℝ))
    (hp : MatrixProblem horizontalDir P ℱ U) : Equation P U B :=
  equation b hp horizontalDir_skew (horizontal_correction n)

open Construction

theorem projected {r : Fin n} {V : Frame n} (hn : 2 ≤ n) (hv : InChart V r) :
    ∃ (P : ProbabilityMeasure (Sample n))
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Sample n)))
      (Y : ℝ → Sample n → Frame n) (B : Noise n (Sample n)),
      (∀ᵐ ω ∂(P : Measure _), Y 0 ω = V) ∧
      Solution P ℱ Y B 1 n ∧ Equation P Y B ∧ MatrixProblem direction P ℱ Y ∧
      FlagDiffusion P ℱ r (projection Y) ∧
      ∃ A : ℝ → Sample n → State n, (∀ t, Measurable (A t)) ∧
        AllSums P r (flagCoordinates (projection Y) r) A ∧
        Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  obtain ⟨P,ℱ,Y,B,h0,b,hp,h⟩ := Driver.projected hn hv
  exact ⟨P,ℱ,Y,B,h0,b,full b hp,hp,h⟩

end FlagAreas.Stratonovich
