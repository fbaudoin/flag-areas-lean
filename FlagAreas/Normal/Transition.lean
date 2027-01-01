module

public import FlagAreas.Normal.Backward

/-! Conditional transition laws for the global martingale problem. -/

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

theorem ext {μ ν : Measure (FullFlag n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : ∀ f, Smooth f → ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  apply (projectors_embedding n).map_injective
  apply Measure.ext_of_charFunDual
  funext L
  have hc : Continuous (fun z => Complex.exp ((L z : ℂ) * Complex.I)) := by fun_prop
  have hm := (projectors_embedding n).measurable
  rw [charFunDual_apply,charFunDual_apply,
    integral_map hm.aemeasurable hc.aestronglyMeasurable,
    integral_map hm.aemeasurable hc.aestronglyMeasurable]
  let R (M : Mat n) (r : Fin n) := Affine.probe r M
  have hr : ContDiff ℝ 2 R := contDiff_pi.mpr fun r => Affine.probe_smooth r
  refine he _ ⟨fun M => Complex.exp ((L (R M) : ℂ) * Complex.I),
    ((Complex.ofRealCLM.contDiff.comp (L.contDiff.comp hr)).mul contDiff_const).cexp,?_⟩
  intro V
  rw [show projectors (flag V) = R V from funext (projectors_flag V)]

def evolve (μ : Measure (FullFlag n)) (ν : Measure (Frame n)) :=
  (μ.prod ν).map (fun z => act z.2 z.1)

theorem average_eq (p : Diffusion P ℱ X) (q : ContinuousFrame Q 𝒢 V')
    (hg : Continuous g) (A : Set Ω) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    average P Q A X V' g s t =
      ∫ W, g W ∂evolve ((P.restrict A).map (X s)) (Q.map (V' t)) := by
  have hm : Measurable (fun z : FullFlag n × Frame n => act z.2 z.1) :=
    by have h := (joint n).measurable.comp (show Measurable (Prod.swap : FullFlag n × Frame n → _) from measurable_swap)
       exact h
  rw [evolve,Measure.map_prod_map _ _ (p.observed hs) (observed q ht),
    Measure.map_map hm ((p.observed hs).prodMap (observed q ht)),
    integral_map (hm.comp ((p.observed hs).prodMap (observed q ht))).aemeasurable
      hg.aestronglyMeasurable,average,
    show Prod.fst ⁻¹' A = A ×ˢ (univ : Set Γ) by ext; simp,
    ← Measure.prod_restrict,Measure.restrict_univ]
  rfl

theorem at_zero (p : Diffusion P ℱ X) (h0 : ∀ᵐ y ∂Q, V' 0 y = 1)
    (hg : Continuous g) (A : Set Ω) (ht : 0 ≤ t) :
    average P Q A X V' g t 0 = ∫ W, g W ∂(P.restrict A).map (X t) := by
  rw [integral_map (p.observed ht).aemeasurable hg.aestronglyMeasurable,average,
    show Prod.fst ⁻¹' A = A ×ˢ (univ : Set Γ) by ext; simp,
    ← Measure.prod_restrict,Measure.restrict_univ]
  calc
    _ = ∫ z, g (X t z.1) ∂(P.restrict A).prod Q := by
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae h0] with z hz
      simp only [pair,hz,act,one_mul,flag_rep]
    _ = _ := by
      have E := integral_map (μ := (P.restrict A).prod Q) measurable_fst.aemeasurable
        (hg.measurable.comp (p.observed ht)).aestronglyMeasurable
      simpa using E.symm

theorem Diffusion.transition (p : Diffusion P ℱ X) (q : ContinuousFrame Q 𝒢 V')
    (hq : MatrixProblem direction Q 𝒢 V') (h0 : ∀ᵐ y ∂Q, V' 0 y = 1)
    (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s.toNNReal] A) (ht : s ≤ t) :
    (P.restrict A).map (X t) =
      evolve ((P.restrict A).map (X s)) (Q.map (V' (t-s))) := by
  unfold evolve
  apply ext
  intro g h
  rw [← at_zero p h0 (smooth_cont h) A (hs.trans ht),backward p q hq h hs hA ht]
  exact average_eq p q (smooth_cont h) A hs (sub_nonneg.mpr ht)

end FlagAreas.Normal
