module

public import FlagAreas.Berger.Rotate

/-! Averaging uniformly bounded families of moment equations. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}


variable {Γ : Type*} [MeasurableSpace Γ] {Q : Measure Γ} [IsFiniteMeasure Q]
    {L : Form n} {s b : ℝ} {M : Γ → ℕ → ℕ → ℝ → ℂ}

theorem Evolution.average (h : ∀ y, Evolution L b s (M y))
    (hm : ∀ p q t, s ≤ t → Measurable (fun y => M y p q t))
    (hb : ∀ p q, ∃ C : ℝ, ∀ y t, s ≤ t → ‖M y p q t‖ ≤ C) :
    Evolution L b s (fun p q t => ∫ y, M y p q t ∂Q) := by
  constructor
  · intro p q
    obtain ⟨C,hC⟩ := hb p q
    exact continuousOn_of_dominated (F := fun t y => M y p q t) (bound := fun _ => C)
      (fun t ht => (hm p q t ht).aestronglyMeasurable)
      (fun t ht => Eventually.of_forall fun y => hC y t ht)
      (integrable_const _) (Eventually.of_forall fun y => (h y).cont p q)
  intro p q t ht
  let a := source L p q
  let d : ℂ := ↑(decay n b p q)
  let G (t : ℝ) (y : Γ) := a * M y (p-1) (q-1) t - d * M y p q t
  obtain ⟨C,hC⟩ := hb p q
  obtain ⟨D,hD⟩ := hb (p-1) (q-1)
  have hi (p q : ℕ) : Integrable (fun y => M y p q t) Q := by
    obtain ⟨R,hR⟩ := hb p q
    exact (integrable_const R).mono' (hm p q t ht.le).aestronglyMeasurable
      (Eventually.of_forall fun y => hR y t ht.le)
  have hG : Integrable (G t) Q :=
    ((hi _ _).const_mul a).sub ((hi _ _).const_mul d)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r y => M y p q r) (F' := G) (bound := fun _ => ‖a‖*D + ‖d‖*C)
    (Ioi_mem_nhds ht) ((eventually_gt_nhds ht).mono fun r hr =>
      (hm p q r hr.le).aestronglyMeasurable)
    (hi p q) hG.aestronglyMeasurable
    (Eventually.of_forall fun y r hr => (norm_sub_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hD y r (le_of_lt hr)) (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC y r (le_of_lt hr)) (norm_nonneg _)))))
    (integrable_const _) (Eventually.of_forall fun y r hr => (h y).deriv p q r hr)
  have H := hd.2
  unfold G at H
  rw [integral_sub ((hi _ _).const_mul a) ((hi _ _).const_mul d),
    integral_const_mul,integral_const_mul] at H
  exact H

end FlagAreas.Berger
