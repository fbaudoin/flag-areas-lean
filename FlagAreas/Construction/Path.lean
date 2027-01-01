module

public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Compact path laws before selection of a continuous modification. -/

open Filter MeasureTheory Topology

@[expose] public noncomputable section

namespace FlagAreas.Construction

/-- All functions with the product topology and its full Borel σ-algebra.
For uncountable time this can be larger than the cylinder σ-algebra. -/
def Raw (I S : Type*) := I → S

namespace Raw

variable {I S : Type*}

def mk (f : I → S) : Raw I S := f

def eval (i : I) (x : Raw I S) : S := (show I → S from x) i

@[simp] theorem eval_mk (f : I → S) (i : I) : eval i (mk f) = f i := rfl

variable [TopologicalSpace S]

instance : TopologicalSpace (Raw I S) := inferInstanceAs (TopologicalSpace (I → S))
instance : MeasurableSpace (Raw I S) := borel _
instance : BorelSpace (Raw I S) := ⟨rfl⟩
instance [CompactSpace S] : CompactSpace (Raw I S) := inferInstanceAs (CompactSpace (I → S))
instance [T2Space S] : T2Space (Raw I S) := inferInstanceAs (T2Space (I → S))

@[fun_prop] theorem continuous_eval (i : I) : Continuous (eval i (S := S)) :=
  continuous_apply i

theorem continuous_mk {X : Type*} [TopologicalSpace X] {f : X → I → S}
    (h : ∀ i, Continuous (fun x => f x i)) : Continuous (fun x => mk (f x)) :=
  continuous_pi h

variable [CompactSpace S] [T2Space S]

/-- One filter works simultaneously for every continuous observable. -/
theorem limit (μ : ℕ → ProbabilityMeasure (Raw I S)) :
    ∃ (P : ProbabilityMeasure (Raw I S)) (l : Filter ℕ), l.NeBot ∧ l ≤ atTop ∧
      ∀ f : Raw I S → ℝ, Continuous f →
        Tendsto (fun n => ∫ x, f x ∂(μ n : Measure _)) l (𝓝 (∫ x, f x ∂(P : Measure _))) := by
  obtain ⟨P, _, hP⟩ := isCompact_univ.exists_mapClusterPt
    (f := atTop) (u := μ) (by simp)
  obtain ⟨l, hl, h⟩ := mapClusterPt_iff_ultrafilter.mp hP
  refine ⟨P, l, inferInstance, hl, fun f hf => ?_⟩
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)

end Raw
end FlagAreas.Construction
