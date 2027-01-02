module

public import FlagAreas.Yor.Radians

/-! The winding-number identity in radians, for any choice of representatives. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Yor

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge Spectral

open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Ω → Lift n} {f : Lift n → ℝ≥0∞}

variable {X : Ω → Coord n} {Y : Ω → State n} {U : Coord n → ℝ≥0∞}
    {V : Coord n → State n → ℝ≥0∞}


variable [IsProbabilityMeasure P] [IsFiniteMeasure μ]

def angle (a : Lift n) := radians a.2

theorem angle_atoms (ref : Reference μ) (hn : 0 < n) (hz : ∀ i, z i ≠ 0)
    (hf : Measurable f) (hm : Measurable L)
    (hl : P.map L = ((law 0 μ).prod volume).withDensity f)
    {p : Row n → ℝ≥0∞} (hp : Measurable p)
    (hd : P.map (point z ∘ L) = (normalized n).withDensity p) :
    ∀ᵐ w ∂normalized n, p w ≠ 0 → p w ≠ ∞ → ∀ k,
      condDistrib (angle ∘ L) (point z ∘ L) P w {angle (branch z k w)} =
        f (branch z k w) / p w := by
  have ha : Measurable (angle (n := n)) := (rad_meas n).comp measurable_snd
  have H := fiber ref hn hz hm hl
  have G := condDistrib_comp ((point_meas z).comp hm).aemeasurable hm.aemeasurable ha (μ := P)
  unfold Filter.EventuallyEq at G
  rw [hd,ae_withDensity_iff hp] at H G
  filter_upwards [H,G,atoms ref hn hz hf hm hl hp hd] with w hw hg he h0 ht k
  rw [show condDistrib (angle ∘ L) (point z ∘ L) P w = _ from hg h0,
    Kernel.map_apply _ ha,Measure.map_apply ha (measurableSet_singleton _),← he h0 ht k]
  apply measure_congr
  filter_upwards [hw h0] with a ha'
  change radians a.2 = radians (branch z k w).2 ↔ a = branch z k w
  refine ⟨fun h => Prod.ext ?_ (Function.LeftInverse.injective revolutions_radians h),
    fun h => by rw [h]⟩
  exact congrArg (@Prod.fst (Coord n) (Torus n)) ha'

def spherePoint (z : Row n) (x : Coord n) (a : State n) :=
  point z (x,revolutions a)

theorem formula (ref : Reference μ) (hn : 0 < n) (hz : ∀ i, z i ≠ 0)
    (hx : Measurable X) (hy : Measurable Y)
    (hu : Measurable U) (hv : Measurable (Function.uncurry V))
    (hr : P.map X = (law 0 μ).withDensity U)
    (hc : ∀ᵐ x ∂P.map X, condDistrib Y X P x = volume.withDensity (V x))
    {p : Row n → ℝ≥0∞} (hp : Measurable p)
    (hd : P.map (fun ω => spherePoint z (X ω) (Y ω)) = (normalized n).withDensity p) :
    ∀ᵐ w ∂normalized n, p w ≠ 0 →
      ∀ a : State n, wrap (revolutions a) = (polar z w).2 → ∀ k : WindingIndex n,
        condDistrib Y (fun ω => spherePoint z (X ω) (Y ω)) P w {a + radians (grid k)} =
          factor n * (U (masses w) * V (masses w) (a + radians (grid k))) / p w := by
  let L (ω : Ω) := (X ω,revolutions (Y ω))
  have hm : Measurable L := hx.prodMk ((revolutions_cont n).measurable.comp hy)
  have H := angle_atoms ref hn hz (joint_meas hu hv) hm (convert_law ref hn hx hy hu hv hr hc) hp hd
  rw [show angle ∘ L = Y by funext ω;exact radians_revolutions _] at H
  have hfin : ∫⁻ w, p w ∂normalized n ≠ ∞ := by
    rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,← hd]
    exact measure_ne_top _ _
  filter_upwards [H,ae_lt_top hp hfin] with w hw ht h0 a ha k
  let j := index (revolutions a) + k
  have he : angle (branch z j w) = a + radians (grid k) := by
    change radians (Period.repr (polar z w).2 + grid j) = _
    rw [← ha,show grid j = grid (index (revolutions a)) + grid k by ext i;simp [Period.grid,j],
      ← add_assoc,repr_index,show ∀ x y : Coord n, radians (x+y) = radians x + radians y from
        fun x y => by simp [radians,smul_add],radians_revolutions]
  rw [← he]
  exact hw h0 ht.ne j


theorem coordinates (x : Coord n) (a : State n) (i : Fin n) :
    spherePoint (fun _ => 1) x a i =
      ↑(√(x i)) * Complex.exp (↑(a i) * Complex.I) := by
  change (↑(√(x i) / ‖(1 : ℂ)‖) : ℂ) * phase (wrap (revolutions a)) i * 1 = _
  rw [Surface.phase_wrap,norm_one,div_one,mul_one]
  simp [revolutions,← mul_assoc,Real.pi_ne_zero]

end FlagAreas.Yor
