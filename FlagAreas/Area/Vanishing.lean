module

public import FlagAreas.Area.Tagged

/-! A criterion for sums of two-point errors to vanish in probability. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Patching
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Area

variable {S Ω : Type*} [MetricSpace S] [CompactSpace S] [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
    {U : ℝ → Ω → S} {T : ℝ} {F : S → S → ℝ} {G : S × Coeff → S → ℂ}

def squareTest (F : S → S → ℝ) (p : S × Coeff) (x : S) : ℂ :=
  ↑(stepSquare p.2 (F p.1 x))

structure Controlled (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (U : ℝ → Ω → S)
    (F : S → S → ℝ) (G : S × Coeff → S → ℂ) : Prop where
  observed : ∀ t, 0 ≤ t → StronglyMeasurable[ℱ t.toNNReal] (U t)
  paths : ∀ᵐ ω ∂P, ContinuousOn (fun s => U s ω) (Ici 0)
  obs : Continuous (Function.uncurry F)
  drift : Continuous (Function.uncurry G)
  diagonal : ∀ x, F x x = 0
  test : ∀ p, LocalTest P ℱ (fun t ω => squareTest F p (U t ω)) (fun t ω => G p (U t ω))

def meshSum (F : S → S → ℝ) (U : ℝ → Ω → S) {T : ℝ} (M : Mesh T) (N : ℕ) (ω : Ω) :=
  ∑ j ∈ Finset.range (M.size N), increments F U M N ω j

theorem Controlled.tail (h : Controlled P ℱ U F G) (M : Mesh T) (ht : 0 ≤ T)
    {b : ℝ} (hb : 0 ≤ b) (hd : ∀ x c, ‖G (x,c) x‖ ≤ b)
    {ε η : ℝ} (hε : 0 < ε) (hη : b * T < η * (min ε 1)^2) :
    ∀ᶠ N in atTop, P.real {ω | ε ≤ ‖meshSum F U M N ω‖} < η := by
  let F' (p : S × S) := F p.1
  let G' (p : S × S × Coeff) := G (p.1,p.2.2)
  have K : Tagged.Controlled P ℱ U F' G' := by
    refine ⟨h.observed, h.paths, ?_, ?_, fun x _ => h.diagonal x, fun p => h.test (p.1,p.2.2)⟩
    · exact h.obs.comp (show Continuous (fun z : (S × S) × S => (z.1.1,z.2)) by fun_prop)
    · exact h.drift.comp (show Continuous (fun z : (S × S × Coeff) × S =>
        ((z.1.1,z.1.2.2),z.2)) by fun_prop)
  exact K.tail (Tags.left M) ht hb hd hε hη

structure Flat (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (U : ℝ → Ω → S)
    (F : S → S → ℝ) (G : S × Coeff → S → ℂ) : Prop extends Controlled P ℱ U F G where
  zero : ∀ x c, G (x,c) x = 0

theorem Flat.vanish (h : Flat P ℱ U F G) (M : Mesh T) (ht : 0 ≤ T) :
    TendstoInMeasure P (meshSum F U M) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  simp only [sub_zero]
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ =>
    h.trans_le measureReal_nonneg, ?_⟩
  intro η hη
  exact h.tail M ht (le_refl 0) (by simp [h.zero]) hε (by rw [zero_mul]; positivity)

end FlagAreas.Area
