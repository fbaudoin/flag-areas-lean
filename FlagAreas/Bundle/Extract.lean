module

public import FlagAreas.Bundle.Split
public import FlagAreas.SkewProduct.Row

/-! Recover the flag path and diagonal noise from the trace of the full unitary process. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Bundle

variable {n : ℕ} {r : Fin n}
variable {A B D : Mat n} {U : Frame n}

open Complex
open MeasureTheory Driver Area
open scoped NNReal Matrix.Norms.Operator

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Frame n} {Y : Noise n Ω}
    {t : ℝ} {M : Mesh t}

open FlagAreas.Normal FlagAreas.Symmetry FlagAreas.SkewProduct FlagAreas.PathArea
open ProbabilityTheory

variable {Γ : Type*} [b : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 b}
    {Z : ℝ → Γ → Frame n} {V : Frame n} {a : Selection n}
    {W : ℝ≥0 → Berger.Noise → ℝ}

def project (n : ℕ) : Uniqueness.Entries n → FullFlag n :=
  Function.extend Symmetry.entries flag (fun _ => flag 1)

theorem project_meas (n : ℕ) : Measurable (project n) :=
  (entry_embedding n).measurable_extend (flag_measurable n) measurable_const

theorem project_eq (U : Frame n) : project n (Symmetry.entries U) = flag U :=
  (entry_embedding n).injective.extend_apply _ _ _

def flags (z : Uniqueness.Trace n) (t : ℝ≥0) := project n (z t)

theorem flags_meas (n : ℕ) : Measurable (flags (n := n)) :=
  Measurable.of_eval fun t => (project_meas n).comp (measurable_pi_apply t)

omit m in
theorem flags_trace (X : ℝ → Ω → Frame n) (ω : Ω) :
    flags (Uniqueness.tracePath X ω) = flagPath X ω :=
  funext fun _ => project_eq _

omit m in
theorem flags_stage (X : ℝ → Ω → Frame n) (W : ℝ≥0 → Berger.Noise → ℝ)
    (z : Ω × Inputs n) : flags (stage Finset.univ X W z) = flagPath X z.1 := by
  funext s
  let g : Torus n := fun j => Circle.exp (W s (z.2 j) * Real.sqrt 2)
  have he : stage Finset.univ X W z s = Symmetry.entries (X s z.1 * phaseMatrix g) := by
    funext i j
    simp only [stage,Symmetry.entries,rotate_entry,Finset.mem_univ,ite_true,g,Circle.coe_exp,Berger.wave]
  rw [flags,he,project_eq,flag_phase]
  rfl

abbrev Signals (n : ℕ) := ℝ≥0 → Fin n → ℝ

def extract (a : Selection n) (r : Fin n) (z : Uniqueness.Trace n) : Signals n :=
  fun t j => (Berger.liftTrace (rowRead r z) t j - area a r t (flags z) j) / Real.sqrt 2

theorem extract_meas (a : Selection n) (r : Fin n) : Measurable (extract a r) := by
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro j
  have H := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable
  exact ((H.comp ((measurable_pi_apply t).comp
    (Berger.lift_meas.comp (rowRead_meas r)))).sub
    (H.comp ((area_meas a r t).comp (flags_meas n)))).div_const _

def signal (Y : Noise n Ω) (ω : Ω) : Signals n := fun t j => Y j j t ω

def source (W : ℝ≥0 → Berger.Noise → ℝ) (y : Inputs n) : Signals n :=
  fun t j => W t (y j)

theorem signal_meas (h : Developed P ℱ X Y) : Measurable (signal Y) :=
  Measurable.of_eval fun t => Measurable.of_eval fun j => h.meas t.coe_nonneg j j

theorem source_meas (hm : ∀ t, Measurable (W t)) : Measurable (source (n := n) W) :=
  Measurable.of_eval fun t => Measurable.of_eval fun j => (hm t).comp (measurable_pi_apply j)

omit m in
theorem extract_stage {x : Ω} {y : Inputs n}
    (hc : ContinuousOn (fun s => X s x) (Ici 0))
    (hn : ∀ s, 0 ≤ s → InChart (X s x) r)
    (hy : ∀ j, Continuous (fun t => W t (y j)) ∧ W 0 (y j) = 0)
    (he : ∀ t, 0 ≤ t → area a r t (flagPath X x) = wind (rowPath X r) t x) :
    extract a r (stage Finset.univ X W (x,y)) = source W y := by
  funext t j
  have K := congrArg (fun f => (f t).2) (trace_eq hc hn hy)
  change (WithLp.toLp 2 fun i => wind (rowPath X r) t x i + Real.sqrt 2 * W t (y i) : State n)
    = wind (rotatedRow X r W) t (x,y) at K
  have H := congrFun (rotated_trace (U := X) (B := W) r) (x,y)
  rw [Function.comp_apply] at H
  rw [extract,flags_stage,← H,Berger.lift_trace,← K,he t t.coe_nonneg]
  simp [source,mul_div_cancel_left₀]


variable [IsProbabilityMeasure P]

theorem extract_trace (hp : MatrixProblem direction P ℱ X)
    (hn : ∀ᵐ ω ∂P, ∀ s, 0 ≤ s → InChart (X s ω) r)
    (h : Solution P ℱ X Y 1 n) (ha : Realizes (P.map (flagPath X)) r a) :
    extract a r ∘ Uniqueness.tracePath X =ᵐ[P] signal Y := by
  obtain ⟨hc,hs⟩ := Realizes.read h.continuous ha
  have he : flagCoordinates (projection X) r = affine X r := flagCoordinates_eq X r
  rw [he] at hs
  have H := winding_split r hp hn h hs.left (hc.mono fun _ hx => hx.continuousOn)
  filter_upwards [H] with x hx
  funext s j
  have K : rowRead r (Uniqueness.tracePath X x) = Berger.tracePath (rowPath X r) x := rfl
  rw [Function.comp_apply,extract,flags_trace,K,Berger.lift_trace,hx s s.coe_nonneg j]
  simp [signal,mul_div_cancel_left₀]

end FlagAreas.Bundle
