module

public import FlagAreas.Strong.Tests

/-! Any matrix Itô solution solves the martingale problem and recovers its drivers. -/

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

variable {a d R T : ℝ}

open scoped FlagAreas.Normal

variable {Γ : Type*} [m' : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 m'} {Y : Noise n Γ} {W : Γ → Frame n}
    {f : ℝ → Input n → Frame n}


open Construction.Dyadic (sample_bounds)


variable {D : Directions n} {V : ℝ → Γ → Frame n}

theorem identify (p : Solution P ℱ U B c a) (hp : MatrixProblem D P ℱ U)
    (q : ContinuousFrame Q 𝒢 V) (y : Brownian Q 𝒢 Y c) (u : Ito Q V Y a)
    (h : Q.map (V 0) = P.map (U 0)) :
    MatrixProblem D Q 𝒢 V ∧ Developed Q 𝒢 V Y := by
  obtain ⟨f,hf,e⟩ := solution_map p.continuous p.drivers p.equation
  have E := matching p.continuous p.drivers (start_meas q) y h
  obtain ⟨r,hr⟩ := realize p hf e (start_meas q) y E
  have H := transfer_problem p.continuous p.drivers hf e (start_meas q) y E hp
  have he := pathwise r.continuous q y r.equation u hr
  constructor
  · intro F hF
    apply (H F hF).congr
    filter_upwards [he] with x hx t ht
    rw [hx t ht]
    exact ⟨rfl,rfl⟩
  intro i j
  refine ⟨y.adapted i j,?_⟩
  intro t ht M
  refine TendstoInMeasure.congr_left (fun N => ?_) ((r.recover i j).2 t ht M)
  filter_upwards [he] with x hx
  unfold meshSum
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold increments
  rw [hx _ (M.nonneg ht N _),hx _ (M.nonneg ht N _)]

theorem converse [NeZero n] (hD : ∀ i j, Skew (D i j)) (hd : Diagonal D c)
    (ha : Correction D a) (q : ContinuousFrame Q 𝒢 V) (y : Brownian Q 𝒢 Y c)
    (u : Ito Q V Y a) : MatrixProblem D Q 𝒢 V ∧ Developed Q 𝒢 V Y := by
  obtain ⟨R,X,p,i,hx,hc⟩ := Construction.matrix_solution_continuous (1 : Frame n) hD
  let μ := Q.map (V 0)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (Normal.observed q le_rfl).aemeasurable).mpr inferInstance
  have H := Mixture.motion_problem μ p hx hc
  obtain ⟨B,h⟩ := Driver.solve (Mixture.motion_cont μ p) H hD hd ha
  exact identify h H q y u (Mixture.motion_initial (μ := μ) i).symm

theorem iff_ito [NeZero n] (hD : ∀ i j, Skew (D i j)) (hd : Diagonal D c)
    (ha : Correction D a) (q : ContinuousFrame Q 𝒢 V) :
    MatrixProblem D Q 𝒢 V ↔ ∃ Y, Brownian Q 𝒢 Y c ∧ Ito Q V Y a := by
  constructor
  · intro H
    obtain ⟨Y,h⟩ := Driver.solve q H hD hd ha
    exact ⟨Y,h.drivers,h.equation⟩
  · rintro ⟨Y,y,u⟩
    exact (converse hD hd ha q y u).1

end FlagAreas.Strong
