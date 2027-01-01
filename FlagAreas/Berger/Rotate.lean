module

public import FlagAreas.Berger.Law

/-! Adding an independent common angular noise to sphere moments. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}


variable {L : Form n} {s b c d : ℝ} {M : ℕ → ℕ → ℝ → ℂ}
  {F : ℝ → ℝ → ℂ}

theorem Evolution.rotate (h : Evolution L b s M) (he : d^2 = b^2 + c^2)
    (hc : ∀ u, ContinuousOn (F u) (Ici s))
    (hf : ∀ u t, s < t → HasDerivAt (F u) (-((u:ℂ)^2/2) * F u t) t) :
    Evolution L d s (fun p q t => M p q t * F ((p-q : ℝ)*c) t) := by
  refine ⟨fun p q => (h.cont p q).mul (hc _),?_⟩
  intro p q t ht
  have H := (h.deriv p q t ht).mul (hf ((p-q : ℝ)*c) t ht)
  convert H using 1
  have e : source L p q * (M (p-1) (q-1) t *
      F (((↑(p-1) : ℝ) - ↑(q-1))*c) t) =
      source L p q * (M (p-1) (q-1) t * F ((p-q : ℝ)*c) t) := by
    by_cases hp : p = 0
    · simp [source,hp]
    by_cases hq : q = 0
    · simp [source,hq]
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ q), sub_sub_sub_cancel_right]
  rw [e]
  unfold decay
  rw [he]
  push_cast
  ring

end FlagAreas.Berger
