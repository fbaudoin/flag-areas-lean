module

public import FlagAreas.Mixture.Frame

/-! Gathering conditional convergence on sections of a probability product. -/

open Filter Topology MeasureTheory Set

@[expose] public noncomputable section

namespace FlagAreas.Mixture

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem in_measure {f : ℕ → Ω × Γ → ℝ} {g : Ω × Γ → ℝ}
    (hf : ∀ k, Measurable (f k)) (hg : Measurable g)
    (h : ∀ᵐ x ∂P, TendstoInMeasure Q (fun k y => f k (x,y)) atTop (fun y => g (x,y))) :
    TendstoInMeasure (P.prod Q) f atTop g := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  let A (k : ℕ) := {z | ε ≤ ‖f k z - g z‖}
  have ha (k : ℕ) : MeasurableSet (A k) := measurableSet_le measurable_const ((hf k).sub hg).norm
  let F (k : ℕ) := (A k).indicator (fun _ => (1:ℝ))
  have hi (k : ℕ) : Integrable (F k) (P.prod Q) := (integrable_const _).indicator (ha k)
  have he (k : ℕ) : (P.prod Q).real (A k) = ∫ x, ∫ y, F k (x,y) ∂Q ∂P := by
    rw [← integral_prod _ (hi k)]
    simp [F,integral_indicator (ha k)]
  change Tendsto (fun k => (P.prod Q).real (A k)) atTop _
  simp_rw [he]
  rw [show (0:ℝ) = ∫ _ : Ω, (0:ℝ) ∂P by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun k => (hi k).integral_prod_left.aestronglyMeasurable)
    (integrable_const _) (fun k => .of_forall fun x => ?_) ?_
  · simpa using norm_integral_le_of_norm_le_const (μ := Q) (f := fun y => F k (x,y))
      (C := 1) (.of_forall fun y => by simp [F,indicator];split <;> simp)
  filter_upwards [h] with x hx
  refine (tendstoInMeasure_iff_measureReal_norm.mp hx ε hε).congr (fun k => ?_)
  have H := measurable_prodMk_left (x := x) (ha k)
  change Q.real ((fun y => (x,y)) ⁻¹' A k) = _
  simp only [F,← indicator_comp_right,integral_indicator H,Function.comp_apply,setIntegral_const,smul_eq_mul,mul_one]

theorem weak {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {ν : ProbabilityMeasure E} {Y : ℝ → Ω × Γ → E} (hm : ∀ t, Measurable (Y t))
    (h : ∀ᵐ x ∂P, Tendsto (fun t => Q.toProbabilityMeasure.map (fun y => Y t (x,y)))
      atTop (𝓝 ν)) :
    Tendsto (fun t => (P.prod Q).toProbabilityMeasure.map (Y t)) atTop (𝓝 ν) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  let g (t : ℝ) (z : Ω × Γ) := f (Y t z)
  have hi (t) : Integrable (g t) (P.prod Q) :=
    Integrable.of_bound (f.continuous.measurable.comp (hm t)).aestronglyMeasurable ‖f‖
      (.of_forall fun _ => f.norm_coe_le_norm _)
  have he (t) : ∫ z, f z ∂((P.prod Q).toProbabilityMeasure.map (Y t) : Measure _) =
      ∫ x, ∫ y, g t (x,y) ∂Q ∂P := by
    change ∫ z, f z ∂(P.prod Q).map (Y t) = _
    rw [integral_map (hm t).aemeasurable f.continuous.aestronglyMeasurable]
    exact integral_prod (g t) (hi t)
  simp_rw [he]
  rw [show (∫ z, f z ∂(ν : Measure _)) = ∫ _x, (∫ z, f z ∂(ν : Measure _)) ∂P by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    (.of_forall fun t => (hi t).integral_prod_left.aestronglyMeasurable)
    (.of_forall fun t => .of_forall fun x => ?_) (integrable_const _) ?_
  · simpa using norm_integral_le_of_norm_le_const (μ := Q) (f := fun y => g t (x,y))
      (C := ‖f‖) (.of_forall fun _ => f.norm_coe_le_norm _)
  filter_upwards [h] with x hx
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hx f).congr fun t => ?_
  exact integral_map (μ := Q) (f := f) (φ := fun y => Y t (x,y))
    ((hm t).comp measurable_prodMk_left).aemeasurable f.continuous.aestronglyMeasurable

end FlagAreas.Mixture
