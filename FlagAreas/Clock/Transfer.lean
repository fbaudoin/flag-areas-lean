module

public import FlagAreas.Clock.Adapted
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Weak limits under an independent random time change. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Clock

variable {n : ℕ} {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Y : ℝ → Ω → State n} {C : ℝ → Γ → ℝ} {ν : ProbabilityMeasure (State n)}

theorem random_times (hm : Measurable (Function.uncurry Y))
    (hc : ∀ t, Measurable (C t)) (ht : ∀ᵐ y ∂Q, Tendsto (fun t => C t y) atTop atTop)
    (hy : Tendsto (fun t => P.toProbabilityMeasure.map (Y t)) atTop (𝓝 ν)) :
    Tendsto (fun t => (P.prod Q).toProbabilityMeasure.map (fun p => Y (C t p.2) p.1))
      atTop (𝓝 ν) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  let g (t : ℝ) (p : Ω × Γ) := f (Y (C t p.2) p.1)
  have hg (t) : Measurable (g t) :=
    f.continuous.measurable.comp (hm.comp (((hc t).comp measurable_snd).prodMk measurable_fst))
  have hi (t) : Integrable (g t) (P.prod Q) :=
    Integrable.of_bound (hg t).aestronglyMeasurable ‖f‖ (.of_forall fun _ => f.norm_coe_le_norm _)
  have he (t) : ∫ z, f z ∂((P.prod Q).toProbabilityMeasure.map
        (fun p => Y (C t p.2) p.1) : Measure _) =
      ∫ y, ∫ x, g t (x,y) ∂P ∂Q := by
    change ∫ z, f z ∂(P.prod Q).map (fun p => Y (C t p.2) p.1) = _
    rw [integral_map (φ := fun p : Ω × Γ => Y (C t p.2) p.1) (hm.comp (((hc t).comp measurable_snd).prodMk
      measurable_fst)).aemeasurable f.continuous.aestronglyMeasurable]
    exact integral_prod_symm (g t) (hi t)
  simp_rw [he]
  rw [show (∫ z, f z ∂(ν : Measure _)) = ∫ _y, (∫ z, f z ∂(ν : Measure _)) ∂Q by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    (.of_forall fun t => (hi t).integral_prod_right.aestronglyMeasurable)
    (.of_forall fun t => .of_forall fun y => ?_) (integrable_const _) ?_
  · simpa using norm_integral_le_of_norm_le_const (μ := P) (f := fun x => g t (x,y))
      (C := ‖f‖) (.of_forall fun _ => f.norm_coe_le_norm _)
  filter_upwards [ht] with y h
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hy f).comp h).congr'
    (.of_forall fun t => ?_)
  exact integral_map (μ := P) (f := f) (φ := Y (C t y)) (hm.comp
    (measurable_const.prodMk measurable_id)).aemeasurable f.continuous.aestronglyMeasurable

theorem scale {c : ℝ} {A : ℝ → Ω → ℝ}
    (hm : ∀ t, Measurable (Y t)) (ha : ∀ t, Measurable (A t))
    (hl : ∀ᵐ x ∂P, Tendsto (fun t => A t x) atTop (𝓝 c))
    (hy : Tendsto (fun t => P.toProbabilityMeasure.map (Y t)) atTop (𝓝 ν)) :
    Tendsto (fun t => P.toProbabilityMeasure.map (fun x => A t x • Y t x))
      atTop (𝓝 (ν.map (fun z => c • z))) := by
  refine tendsto_iff_seq_tendsto.mpr fun u hu => ?_
  have h : TendstoInDistribution (fun i => Y (u i)) atTop id (fun _ => P) (ν : Measure _) := by
    refine ⟨fun i => (hm _).aemeasurable,measurable_id.aemeasurable,?_⟩
    have e : ((ν : Measure _).map id).toProbabilityMeasure = ν := by
      apply Subtype.ext
      exact Measure.map_id
    rw [e]
    exact hy.comp hu
  have hh : TendstoInMeasure P (fun i => A (u i)) atTop (fun _ => c) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => (ha _).aestronglyMeasurable)
      (hl.mono fun _ hx => hx.comp hu)
  exact (h.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : State n × ℝ => p.2 • p.1) (by fun_prop) hh
    (fun _ => (ha _).aemeasurable)).tendsto

def standard (n : ℕ) : ProbabilityMeasure (State n) :=
  ⟨(Measure.pi (fun _ : Fin n => cauchyMeasure 0 1)).map (WithLp.toLp 2),
    (Measure.isProbabilityMeasure_map_iff
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable).mpr inferInstance⟩

theorem standard_scale (hn : 2 ≤ n) :
    (limitLaw n).map (fun z => ((n:ℝ)-1)⁻¹ • z) = standard n := by
  have ha : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  apply Subtype.ext
  change ((limitLaw n).map (fun z => ((n:ℝ)-1)⁻¹ • z) : Measure (State n)) = (standard n : Measure (State n))
  apply Measure.ext_of_charFun
  funext u
  rw [ProbabilityMeasure.toMeasure_map,charFun_map_smul,charFun_limitLaw hn]
  change _ = charFun ((Measure.pi (fun _ : Fin n => cauchyMeasure 0 1)).map (WithLp.toLp 2)) u
  rw [charFun_pi,limitValue,Finset.mul_sum,Real.exp_sum,Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [charFun_cauchy_zero]
  congr 2
  simp only [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos ha,NNReal.coe_one]
  field_simp

end FlagAreas.Clock
