module

public import FlagAreas.Uniqueness.Translation

/-! Propagating equality of weighted marginal laws between two solutions. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Construction
open scoped NNReal Matrix.Norms.Operator BigOperators

@[expose] public noncomputable section

namespace FlagAreas.Uniqueness

variable {n : ℕ} {D : Directions n} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
    {U : ℝ → Ω → Frame n} {s t : ℝ} {A : Set Ω} {F : Mat n → ℂ}
variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {ℱ' : Filtration ℝ≥0 m'}
    {V : ℝ → Ω' → Frame n} {B : Set Ω'}

def Agree (P : Measure Ω) (U : ℝ → Ω → Frame n) (A : Set Ω)
    (Q : Measure Ω') (V : ℝ → Ω' → Frame n) (B : Set Ω') (s : ℝ) :=
  ∀ F : Mat n → ℂ, ContDiff ℝ 2 F →
    (∫ x in A, F (U s x) ∂P) = ∫ y in B, F (V s y) ∂Q

theorem shifted_eq (p : ContinuousFrame P ℱ U) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hF : ContDiff ℝ 2 F) (L : ℂ →L[ℝ] ℝ) (W : Frame n) :
    shifted P U A s F L t W =
      L (∫ x in A, translate F W (U (t+s) x) ∂P) :=
  L.integral_comp_comm (obs_int p (translate_smooth hF W).continuous (add_nonneg ht hs)).restrict

theorem Agree.propagate [NeZero n] (h : Agree P U A Q V B s)
    (hD : ∀ i j, Skew (D i j))
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (q : ContinuousFrame Q ℱ' V) (hq : MatrixProblem D Q ℱ' V)
    (hs : 0 ≤ s) (hst : s ≤ t)
    (hA : MeasurableSet[ℱ s.toNNReal] A) (hB : MeasurableSet[ℱ' s.toNNReal] B) :
    Agree P U A Q V B t := by
  intro F hF
  have H (L : ℂ →L[ℝ] ℝ) :
      L (∫ x in A, F (U t x) ∂P) = L (∫ y in B, F (V t y) ∂Q) := by
    have hu := evolution hD p hp hs hA hF L
    have hv := evolution hD q hq hs hB hF L
    have he (W : Frame n) : shifted P U A s F L 0 W = shifted Q V B s F L 0 W := by
      rw [shifted_eq p hs le_rfl hF, shifted_eq q hs le_rfl hF, zero_add,
        h _ (translate_smooth hF W)]
    have ht := sub_nonneg.mpr hst
    have eq := le_antisymm (hu.compare hv (fun W => (he W).le) ht 1)
      (hv.compare hu (fun W => (he W).ge) ht 1)
    rw [shifted_eq p hs ht hF, shifted_eq q hs ht hF] at eq
    simpa [translate] using eq
  exact Complex.ext (H Complex.reCLM) (H Complex.imCLM)

end FlagAreas.Uniqueness
