module

public import FlagAreas.Strong.Joint
public import FlagAreas.Strong.Equation
public import FlagAreas.Mixture.Frame
public import FlagAreas.Construction.Solution

/-! Strong existence for prescribed Brownian drivers and random initial frames. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Strong

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {B : Noise n Ω}
    {s t : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P]
    {c : Rates n}

open ProbabilityTheory

variable {a d R T : ℝ} {V : ℝ → Ω → Frame n}

open scoped FlagAreas.Normal

variable {Γ : Type*} [m' : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 m'} {Y : Noise n Γ} {W : Γ → Frame n}
    {f : ℝ → Input n → Frame n}


open Construction.Dyadic (sample_bounds)


def Solves (Q : Measure Γ) (𝒢 : Filtration ℝ≥0 m') (W : Γ → Frame n)
    (Y : Noise n Γ) (c : Rates n) (a : ℝ) :=
  ∃ X, Solution Q 𝒢 X Y c a ∧ X 0 =ᵐ[Q] W ∧
    ∀ V, ContinuousFrame Q 𝒢 V → Ito Q V Y a → V 0 =ᵐ[Q] W →
      ∀ᵐ x ∂Q, ∀ t, 0 ≤ t → X t x = V t x

theorem on_space (p : Solution P ℱ U B c a)
    (hw : Measurable[𝒢 0] W) (y : Brownian Q 𝒢 Y c)
    (init : Q.map W = P.map (U 0)) : Solves Q 𝒢 W Y c a := by
  obtain ⟨f,hf,e⟩ := solution_map p.continuous p.drivers p.equation
  obtain ⟨q,hq⟩ := realize p hf e hw y (matching p.continuous p.drivers hw y init)
  exact ⟨_,q,hq,fun V r v hv => pathwise q.continuous r y q.equation v (hq.trans hv.symm)⟩

theorem strong [NeZero n] {D : Directions n}
    (hD : ∀ i j, Skew (D i j)) (hd : Diagonal D c) (ha : Correction D a)
    (hw : Measurable[𝒢 0] W) (y : Brownian Q 𝒢 Y c) : Solves Q 𝒢 W Y c a := by
  obtain ⟨R,X,p,i,hx,hc⟩ := Construction.matrix_solution_continuous (1 : Frame n) hD
  let μ := Q.map W
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hw.mono (𝒢.le _) le_rfl).aemeasurable).mpr inferInstance
  obtain ⟨B,h⟩ := Driver.solve (Mixture.motion_cont μ p)
    (Mixture.motion_problem μ p hx hc) hD hd ha
  exact on_space h hw y (Mixture.motion_initial (μ := μ) i).symm

theorem full [NeZero n] (hw : Measurable[𝒢 0] W) (y : Brownian Q 𝒢 Y 1) :
    Solves Q 𝒢 W Y 1 n :=
  strong direction_skew (full_diagonal n) (full_correction n) hw y

theorem horizontal [NeZero n] (hw : Measurable[𝒢 0] W) (y : Brownian Q 𝒢 Y (off n)) :
    Solves Q 𝒢 W Y (off n) (n-1 : ℝ) :=
  strong horizontalDir_skew (horizontal_diagonal n) (horizontal_correction n) hw y

end FlagAreas.Strong
