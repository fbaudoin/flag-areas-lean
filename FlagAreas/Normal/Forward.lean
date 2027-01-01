module

public import FlagAreas.Normal.Pair

/-! The two time derivatives of a flag acted on by independent unitary motion agree. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 k}
    {V' : ℝ → Γ → Frame n} {s t u : ℝ} {A : Set Ω} {g : FullFlag n → ℂ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def generator (h : Smooth g) (W : FullFlag n) := h.laplacian W / 2

theorem smooth_cont (h : Smooth g) : Continuous g := (quotient_map n).continuous_iff.mpr h.continuous

theorem gen_cont (h : Smooth g) : Continuous (generator h) :=
  ((quotient_map n).continuous_iff.mpr h.lap_cont : Continuous h.laplacian).div_const _

omit [IsProbabilityMeasure P] in
theorem bounded (p : Diffusion P ℱ X) (h : Smooth g) :
    BoundedTest P (fun t x => g (X t x)) (fun t x => generator h (X t x)) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (smooth_cont h).continuousOn
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn (gen_cont h).continuousOn
  refine ⟨fun t ht => (h.meas.comp (p.observed ht)).aestronglyMeasurable,
    fun t ht => ((gen_cont h).measurable.comp (p.observed ht)).aestronglyMeasurable,
    p.paths.mono fun _ hx => (gen_cont h).comp_continuousOn hx,
    max (max C D) 0,le_max_right _ _,.of_forall fun x t _ => ?_⟩
  exact ⟨(hC _ trivial).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (hD _ trivial).trans ((le_max_right _ _).trans (le_max_left _ _))⟩

theorem first (p : Diffusion P ℱ X) (q : ContinuousFrame Q 𝒢 V')
    (h : Smooth g) (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s.toNNReal] A)
    (ht : s < t) (hu : 0 ≤ u) :
    HasDerivAt (fun v => average P Q A X V' g v u)
      (average P Q A X V' (generator h) t u) t := by
  have ha := ℱ.le _ _ hA
  apply SkewProduct.section_deriv (f := fun a z => g (pair X V' a u z))
    (g := fun a z => generator h (pair X V' a u z)) (measurable_fst ha) ht
    (fun a ha => pair_int p q (smooth_cont h) (hs.trans ha.le) hu)
    (fun a ha => pair_int p q (gen_cont h) (hs.trans ha.le) hu)
  · obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn (gen_cont h).continuousOn
    exact ⟨D,fun _ _ _ => hD _ trivial⟩
  intro y a ha
  have k := translate (V' u y) h
  have H := Uniqueness.event_deriv (p.problem _ k) (bounded p k) hs hA ha
  have E (W : FullFlag n) : k.laplacian W = h.laplacian (act (V' u y) W) := lap_translate _ _ _
  simp_rw [E] at H
  exact H

theorem second (p : Diffusion P ℱ X) (q : ContinuousFrame Q 𝒢 V')
    (hq : MatrixProblem direction Q 𝒢 V') (h : Smooth g) (ha : MeasurableSet A)
    (ht : 0 ≤ t) (hu : 0 < u) :
    HasDerivAt (average P Q A X V' g t)
      (average P Q A X V' (generator h) t u) u := by
  apply SkewProduct.other_deriv (f := fun a z => g (pair X V' t a z))
    (g := fun a z => generator h (pair X V' t a z)) (measurable_fst ha) hu
    (fun a ha => pair_int p q (smooth_cont h) ht ha.le)
    (fun a ha => pair_int p q (gen_cont h) ht ha.le)
  · obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn (gen_cont h).continuousOn
    exact ⟨D,fun _ _ _ => hD _ trivial⟩
  intro x a hsa
  let W := rep (X t x)
  have he : MeasurableSet[𝒢 (0:ℝ).toNNReal] {y | (x,y) ∈ Prod.fst ⁻¹' A} := by
    change MeasurableSet[𝒢 (0:ℝ).toNNReal] {y : Γ | x ∈ A}
    by_cases h : x ∈ A <;> simp [h]
  have F := Uniqueness.translate_smooth h.regular W
  have H := Uniqueness.event_deriv (hq _ F) (q.bounded _ F) le_rfl he hsa
  have E (V : Frame n) : Uniqueness.translate h.extensor W V = g (act V (X t x)) :=
    h.eval (V*W)
  have D (V : Frame n) : matrixOperator direction (Uniqueness.translate h.extensor W) V =
      generator h (act V (X t x)) := by
    rw [Symmetry.full_translate h.regular]
    change _ = h.laplacian (flag (V*W)) / 2
    rw [h.lap_of_extension h.eval]
    ring
  simp_rw [E,D] at H
  exact H

end FlagAreas.Normal
