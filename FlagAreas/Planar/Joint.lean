module

public import FlagAreas.Planar.Main
public import FlagAreas.Area.Slutsky

/-! Simultaneous convergence of winding sums and asymptotics for every integral version. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Planar

open Lamperti Area
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ → Ω → Row n} {z : Row n} {s t T : ℝ} {a x : ℂ} {R : ℝ}

variable [IsProbabilityMeasure P]

def vector (M : Mesh T) (Z : ℝ → Ω → Row n) (N : ℕ) (ω : Ω) : State n :=
  WithLp.toLp 2 (fun i => sums M Z i N ω)

theorem joint (p : Brownian P Z z) (hne : ∀ i, z i ≠ 0)
    (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (vector M Z) atTop (wind Z T) := by
  let D (t : ℝ) (ω : Ω) := vector M Z ⌊t⌋₊ ω - wind Z T ω
  have H : TendstoInMeasure P D atTop 0 := by
    refine small_vector fun i => ?_
    have h := (winding p i (hne i) ht M).comp
      (tendsto_nat_floor_atTop (α := ℝ))
    rw [tendstoInMeasure_iff_measureReal_norm] at h ⊢
    intro ε hε
    simp only [sub_zero]
    exact h ε hε
  have K := H.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [tendstoInMeasure_iff_measureReal_norm] at K ⊢
  intro ε hε
  simpa only [D,Function.comp_apply,Nat.floor_natCast,Pi.zero_apply,sub_zero] using K ε hε

open Clock Lamperti.Brownian

theorem limits (p : Brownian P Z z) (hn : 2 ≤ n) (hne : ∀ i, z i ≠ 0)
    {A : ℝ → Ω → State n}
    (h : ∀ t, 0 ≤ t → TendstoInMeasure P (vector (Mesh.uniform t) Z) atTop (A t)) :
    Tendsto (fun t => P.toProbabilityMeasure.map
      (fun w => (inverseSquare Z t w)⁻¹ • A t w)) atTop (𝓝 (limitLaw n)) ∧
    Tendsto (fun t => P.toProbabilityMeasure.map
      (fun w => (2 / log t) • A t w)) atTop (𝓝 (standard n)) := by
  have H := p.windings hn hne
  have he (t : ℝ) (ht : 0 ≤ t) := tendstoInMeasure_ae_unique
    (joint p hne ht (Mesh.uniform t)) (h t ht)
  constructor
  · refine H.random_limit.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    apply Subtype.ext
    exact Measure.map_congr ((he t ht).mono fun ω hω => congrArg
      (fun a : State n => (inverseSquare Z t ω)⁻¹ • a) hω)
  refine H.log_limit.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  apply Subtype.ext
  exact Measure.map_congr ((he t ht).mono fun _ hω => congrArg
    (fun a : State n => (2 / log t) • a) hω)

end FlagAreas.Planar
