module

public import FlagAreas.Affine.Move

/-! Equality of phase-invariant observables propagates beyond any past event. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Construction
open scoped NNReal Matrix.Norms.Operator BigOperators ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Affine

open FlagAreas.Uniqueness

variable {n : ℕ} {r : Fin n} {F : Mat n → ℂ}
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t : ℝ} {A : Set Ω}
variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure Ω'}
    {ℱ' : Filtration ℝ≥0 m'} {V : ℝ → Ω' → Frame n} {B : Set Ω'}
    {Y : ℝ → Ω' → FullFlag n}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def Same (P : Measure Ω) (U : ℝ → Ω → Frame n) (A : Set Ω)
    (Q : Measure Ω') (V : ℝ → Ω' → Frame n) (B : Set Ω') (s : ℝ) :=
  ∀ F : Mat n → ℂ, ContDiff ℝ 2 F → invariant F →
    (∫ x in A, F (U s x) ∂P) = ∫ y in B, F (V s y) ∂Q

theorem mean_eq (p : ContinuousFrame P ℱ U) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hF : ContDiff ℝ 2 F) (L : ℂ →L[ℝ] ℝ) (W : Frame n) :
    mean P U A s F L t W =
      L (∫ x in A, move F W (U (t+s) x) ∂P) :=
  L.integral_comp_comm (obs_int p (move_smooth hF W).continuous (add_nonneg ht hs)).restrict

theorem Same.propagate [NeZero n] (h : Same P U A Q V B s)
    (p : ContinuousFrame P ℱ U) (hp : Problem P ℱ U)
    (q : ContinuousFrame Q ℱ' V) (hq : Problem Q ℱ' V)
    (hs : 0 ≤ s) (hst : s ≤ t)
    (hA : MeasurableSet[ℱ s.toNNReal] A) (hB : MeasurableSet[ℱ' s.toNNReal] B) :
    Same P U A Q V B t := by
  intro F hF hi
  have H (L : ℂ →L[ℝ] ℝ) :
      L (∫ x in A, F (U t x) ∂P) = L (∫ y in B, F (V t y) ∂Q) := by
    have hu := Affine.evolution p hp hs hA hF hi L
    have hv := Affine.evolution q hq hs hB hF hi L
    have he (W : Frame n) : mean P U A s F L 0 W = mean Q V B s F L 0 W := by
      rw [mean_eq p hs le_rfl hF, mean_eq q hs le_rfl hF, zero_add,
        h _ (move_smooth hF W) (hi.move W)]
    have ht := sub_nonneg.mpr hst
    have eq := le_antisymm (hu.compare hv (fun W => (he W).le) ht 1)
      (hv.compare hu (fun W => (he W).ge) ht 1)
    rw [mean_eq p hs ht hF, mean_eq q hs ht hF] at eq
    simpa [move] using eq
  exact Complex.ext (H Complex.reCLM) (H Complex.imCLM)

/-- A column of the rank-one projector for each flag line. -/
def probe (r : Fin n) (M : Mat n) : AffineSpace n :=
  fun p => M p.1 p.2 * conj (M r p.2)

theorem probe_smooth (r : Fin n) : ContDiff ℝ 2 (probe r) := by
  apply contDiff_pi.mpr
  intro p
  exact (Matrix.entryLinearMap ℝ ℂ p.1 p.2).toContinuousLinearMap.contDiff.mul
    (Complex.conjCLE.contDiff.comp
      (Matrix.entryLinearMap ℝ ℂ r p.2).toContinuousLinearMap.contDiff)

theorem probe_eq (r : Fin n) {R S : Frame n} (h : flag R = flag S) :
    probe r R = probe r S := by
  obtain ⟨d,hd,he⟩ := (flag_eq_iff R S).mp h
  funext p
  have H : d p.2 * conj (d p.2) = 1 := by
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,hd]
  simp only [probe,he,map_mul]
  linear_combination -(R p.1 p.2 * conj (R r p.2)) * H

def observe (r : Fin n) (U : ℝ → Ω → Frame n) (s : ℝ) (x : Ω) := probe r (U s x)

omit [IsProbabilityMeasure P] in
theorem observe_meas (r : Fin n) (p : ContinuousFrame P ℱ U) (hs : 0 ≤ s) :
    Measurable (observe r U s) :=
  Measurable.of_eval fun i => p.eval s hs (F := fun M => probe r M i)
    ((continuous_apply i).comp (probe_smooth r).continuous)

theorem Same.observe_map (h : Same P U A Q V B s) (r : Fin n)
    (p : ContinuousFrame P ℱ U) (q : ContinuousFrame Q ℱ' V) (hs : 0 ≤ s) :
    (P.restrict A).map (observe r U s) = (Q.restrict B).map (observe r V s) := by
  apply Measure.ext_of_charFunDual
  funext L
  have hc : Continuous (fun z => Complex.exp ((L z : ℂ) * Complex.I)) := by fun_prop
  rw [charFunDual_apply,charFunDual_apply,
    integral_map (observe_meas r p hs).aemeasurable hc.aestronglyMeasurable,
    integral_map (observe_meas r q hs).aemeasurable hc.aestronglyMeasurable]
  refine h (fun M => Complex.exp ((L (probe r M) : ℂ) * Complex.I))
    ((Complex.ofRealCLM.contDiff.comp (L.contDiff.comp (probe_smooth r))).mul
      contDiff_const).cexp ?_
  intro R S he
  simp only [probe_eq r he]


end FlagAreas.Affine
