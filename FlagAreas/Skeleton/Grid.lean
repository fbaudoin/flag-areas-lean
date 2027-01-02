module

public import FlagAreas.Skeleton.Append

/-! The conditional eigenfunction identities on a finite grid. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Construction
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Skeleton

variable {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
variable {P : Measure (Raw ℝ S)} [IsProbabilityMeasure P] {K : ℝ → Kernel S S}
  [∀ t, IsMarkovKernel (K t)] {s t a b : ℝ} {H : Raw ℝ S → ℝ} {f : S → ℝ} {r : ℝ}


structure Mode (K : ℝ → Kernel S S) (f : S → ℝ) (r : ℝ) : Prop where
  cont : Continuous f
  action : ∀ t, 0 ≤ t → ∀ x, (∫ y, f y ∂K t x) = Real.exp (-r*t) * f x

def value (P : Measure (Raw ℝ S)) (H : Raw ℝ S → ℝ) (f : S → ℝ) (r t : ℝ) :=
  ∫ p, H p * (Real.exp (r*t) * f (Raw.eval t p)) ∂P

theorem before (P : Measure (Raw ℝ S)) [IsProbabilityMeasure P]
    (K : ℝ → Kernel S S) [∀ t, IsMarkovKernel (K t)] (a r : ℝ) (h : Test s H)
    (hf : Continuous f) (hs : s < t) (hb : b < t) :
    value (step P K a t) H f r b = value P H f r b := by
  unfold value
  rw [step_integral P K a t (H := fun p => H p * (Real.exp (r*b) * f (Raw.eval b p))) (by have := h.continuous;fun_prop)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [earlier h hs]
  simp [append,hb]

theorem next (P : Measure (Raw ℝ S)) [IsProbabilityMeasure P]
    (h : Test s H) (hf : Mode K f r) (hs : s < t) (ha : a ≤ t) :
    value (step P K a t) H f r t = value P H f r a := by
  unfold value
  rw [step_integral P K a t (H := fun p => H p * (Real.exp (r*t) * f (Raw.eval t p))) (by have := h.continuous;have := hf.cont;fun_prop)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [earlier h hs]
  simp only [append,Raw.eval_mk,lt_self_iff_false,↓reduceIte,integral_const_mul,
    hf.action _ (sub_nonneg.mpr ha),← mul_assoc (Real.exp _),← Real.exp_add]
  ring_nf

structure Grid (K : ℝ → Kernel S S) (z : S) (D : Finset ℝ) (P : Measure (Raw ℝ S)) : Prop where
  start : ∀ g : S → ℝ, Continuous g → (∫ p, g (Raw.eval 0 p) ∂P) = g z
  property : ∀ s ∈ insert (0:ℝ) D, ∀ b ∈ insert (0:ℝ) D, s ≤ b →
    ∀ f r, Mode K f r → ∀ H, Test s H → value P H f r b = value P H f r s

end FlagAreas.Skeleton
