module

public import FlagAreas.Construction.Past
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Appending one transition at a new time to an arbitrary compact-state path law. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Construction
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Skeleton

variable {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
variable {P : Measure (Raw ℝ S)} [IsProbabilityMeasure P] {K : ℝ → Kernel S S}
  [∀ t, IsMarkovKernel (K t)] {s t a b : ℝ} {H : Raw ℝ S → ℝ} {f : S → ℝ} {r : ℝ}


def append (t : ℝ) (p : Raw ℝ S × S) : Raw ℝ S :=
  Raw.mk (fun v => if v < t then Raw.eval v p.1 else p.2)

omit [CompactSpace S] [MeasurableSpace S] [BorelSpace S] in
theorem append_cont (t : ℝ) : Continuous (append (S := S) t) := by
  apply Raw.continuous_mk
  intro v
  by_cases h : v < t <;> simp only [h,↓reduceIte] <;> fun_prop

omit [CompactSpace S] [MeasurableSpace S] [BorelSpace S] in
theorem earlier (h : Test s H) (hst : s < t) (p : Raw ℝ S × S) :
    H (append t p) = H p.1 := by
  apply h.past
  intro v hv
  exact ite_eq_left (hv.2.trans_lt hst)

def step (P : Measure (Raw ℝ S)) (K : ℝ → Kernel S S) (a t : ℝ) :=
  (P.compProd ((K (t-a)).comap (Raw.eval a) (Raw.continuous_eval a).measurable)).map (append t)

instance step_probability (P : Measure (Raw ℝ S)) [IsProbabilityMeasure P]
    (K : ℝ → Kernel S S) [∀ t, IsMarkovKernel (K t)] (a t : ℝ) :
    IsProbabilityMeasure (step P K a t) :=
  (Measure.isProbabilityMeasure_map_iff (append_cont t).measurable.aemeasurable).mpr inferInstance

theorem step_integral (P : Measure (Raw ℝ S)) [IsProbabilityMeasure P]
    (K : ℝ → Kernel S S) [∀ t, IsMarkovKernel (K t)] (a t : ℝ) (h : Continuous H) :
    ∫ p, H p ∂step P K a t =
      ∫ p, ∫ y, H (append t (p,y)) ∂K (t-a) (Raw.eval a p) ∂P := by
  rw [step,integral_map (append_cont t).measurable.aemeasurable h.aestronglyMeasurable]
  rw [Measure.integral_compProd]
  · rfl
  exact (h.comp (append_cont t)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end FlagAreas.Skeleton
