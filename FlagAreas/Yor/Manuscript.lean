module

public import FlagAreas.Yor.Atoms

/-! Section 5, final lemma. Specialization to absolute angles in radians. -/

open MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Yor

open Period Loop Bridge
open Surface (normalized polar)
variable {n : ℕ} {μ : Measure (Coord n)} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Coord n} {Y : Ω → State n} {U : Coord n → ℝ≥0∞}
    {V : Coord n → State n → ℝ≥0∞} [IsProbabilityMeasure P] [IsFiniteMeasure μ]

def absolute (x : Coord n) (a : State n) : Row n :=
  fun i => ↑(√(x i)) * Complex.exp (↑(a i) * Complex.I)

theorem absolute_eq : absolute (n := n) = spherePoint (fun _ => 1) := by
  funext x a i
  exact (coordinates x a i).symm

/-- All representatives work, in particular those in [0,2π) in each
coordinate. The null set is independent of the representative and index. -/
theorem conditional_atoms (ref : Reference μ) (hn : 0 < n)
    (hx : Measurable X) (hy : Measurable Y)
    (hu : Measurable U) (hv : Measurable (Function.uncurry V))
    (hr : P.map X = (law 0 μ).withDensity U)
    (hc : ∀ᵐ x ∂P.map X, condDistrib Y X P x = volume.withDensity (V x))
    {p : Row n → ℝ≥0∞} (hp : Measurable p)
    (hd : P.map (fun ω => absolute (X ω) (Y ω)) = (normalized n).withDensity p) :
    ∀ᵐ w ∂normalized n, 0 < p w →
      ∀ (x : Coord n) (a : State n), inside x → absolute x a = w → ∀ k : Fin n → ℤ,
        let θ := a + (2*π : ℝ) • WithLp.toLp 2 (fun i => (k i : ℝ))
        condDistrib Y (fun ω => absolute (X ω) (Y ω)) P w {θ} =
          ENNReal.ofReal ((2*π)^n) * (U x * V x θ) / p w := by
  rw [absolute_eq] at hd ⊢
  have hz : ∀ _ : Fin n, (1 : ℂ) ≠ 0 := fun _ => one_ne_zero
  filter_upwards [formula ref hn hz hx hy hu hv hr hc hp hd] with w h hw x a hi ha k
  have e : polar (fun _ => 1) w = (x,wrap (revolutions a)) := by
    rw [← ha]
    exact Surface.polar_vector hz (x,wrap (revolutions a)) hi
  have m : masses w = x := congrArg Prod.fst e
  have H := h hw.ne' a (congrArg Prod.snd e).symm k
  rw [m] at H
  exact H

end FlagAreas.Yor
