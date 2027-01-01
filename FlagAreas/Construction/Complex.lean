module

public import FlagAreas.Construction.Martingale

/-! Complex-valued tests for the limiting process. -/

open Filter MeasureTheory Topology Set
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Construction

theorem Fair.complex {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {M : ℝ → Ω → ℂ}
    (hr : Fair P ℱ (fun t x => (M t x).re)) (hi : Fair P ℱ (fun t x => (M t x).im)) :
    Fair P ℱ M := by
  have he (t : ℝ) : M t = fun x =>
      ((M t x).re : ℂ) + ((M t x).im : ℂ) * Complex.I :=
    funext fun x => (Complex.re_add_im _).symm
  have hint (t : ℝ≥0) : Integrable (M t) P := by
    rw [he]
    exact (hr.int t).ofReal.add ((hi.int t).ofReal.mul_const _)
  refine ⟨?_, hint, ?_⟩
  · intro t
    rw [he]
    exact (Complex.continuous_ofReal.comp_stronglyMeasurable (hr.meas t)).add
      ((Complex.continuous_ofReal.comp_stronglyMeasurable (hi.meas t)).mul
        stronglyMeasurable_const)
  · intro s t hst A ha
    apply Complex.ext
    · exact (Complex.reCLM.integral_comp_comm (hint s).integrableOn).symm.trans
        ((hr.eq s t hst A ha).trans (Complex.reCLM.integral_comp_comm (hint t).integrableOn))
    · exact (Complex.imCLM.integral_comp_comm (hint s).integrableOn).symm.trans
        ((hi.eq s t hst A ha).trans (Complex.imCLM.integral_comp_comm (hint t).integrableOn))

variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure (Raw ℝ S)} {Y : ℝ → Raw ℝ S → S} {F G : S → ℂ}

omit [BorelSpace S] in
theorem Version.comp_map (hv : Version P Y) (F : S → ℂ) (hG : Continuous G)
    (L : ℂ →L[ℝ] ℝ) (t : ℝ) (x : Raw ℝ S) :
    L (compensated (fun r y => F (Y r y)) (fun r y => G (Y r y)) t x) =
      comp Y (L ∘ F) (L ∘ G) t x := by
  have hc : Continuous (fun u => G (Y (max u 0) x)) :=
    hG.comp ((hv.cont x).comp_continuous (continuous_id.max continuous_const)
      fun u => le_max_right u 0)
  simp only [comp, compensated, accumulated, Function.comp_apply, map_sub,
    L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 t)]

variable [CompactSpace S] [IsProbabilityMeasure P] {D : Type*} [Fintype D] [Nonempty D]
    {a : S} {J : ℕ → S → D → S} {l : Filter ℕ} [l.NeBot] {q : S → S → ℝ} {C : ℝ}

theorem Limit.complex_test (h : Limit a J P l) (b : Control J q C) (hv : Version P Y)
    (hF : Continuous F) (hG : Continuous G)
    (hc : ∀ L : ℂ →L[ℝ] ℝ, Consistent J (L ∘ F) (L ∘ G)) :
    LocalTest P (history P) (fun t x => F (Y t x)) (fun t x => G (Y t x)) := by
  have hm (L : ℂ →L[ℝ] ℝ) : Fair P (history P) (fun t x =>
      L (compensated (fun r y => F (Y r y)) (fun r y => G (Y r y)) t x)) := by
    simp only [hv.comp_map F hG L]
    exact h.fair b hv (L.continuous.comp hF) (L.continuous.comp hG) (hc L)
  exact (Fair.complex (hm Complex.reCLM) (hm Complex.imCLM)).localTest

end FlagAreas.Construction
