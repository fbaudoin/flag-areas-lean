module

public import FlagAreas.Euclidean.Wind

/-! The two joint Cauchy limits for the independent radial time change. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Clock
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Euclidean

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}
    {r t s : ℝ} {z : Row n} {G : Ω → Pinned.Path n}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def scaled (B : ℝ≥0 → Γ → ℝ) (r : ℝ) (G : Ω → Pinned.Path n) (t : ℝ) (p : Ω × Γ) :=
  (τ n B r t p.2)⁻¹ • ζ B r G t p

theorem limits (hn : 2 ≤ n) (h : Driver Q B) (r : ℝ) (hg : Measurable G)
    (hl : Tendsto (fun t => P.toProbabilityMeasure.map (fun x => t⁻¹ • angle G t x))
      atTop (𝓝 (limitLaw n))) :
    Tendsto (fun t => (P.prod Q).toProbabilityMeasure.map (scaled B r G t))
      atTop (𝓝 (limitLaw n)) ∧
    Tendsto (fun t => (P.prod Q).toProbabilityMeasure.map (fun p => (2 / log t) • ζ B r G t p))
      atTop (𝓝 (standard n)) := by
  let Y (t : ℝ) (x : Ω) := t⁻¹ • angle G t x
  have hm : Measurable (Function.uncurry Y) := measurable_fst.inv.smul (angle_meas hg)
  have he : Tendsto (fun t => (P.prod Q).toProbabilityMeasure.map (scaled B r G t))
      atTop (𝓝 (limitLaw n)) :=
    random_times hm (τ_meas hn h r) (.of_forall (τ_limit hn h r)) hl
  refine ⟨he,?_⟩
  let A (t : ℝ) (p : Ω × Γ) := 2 * τ n B r t p.2 / log t
  have ha (t) : Measurable (A t) :=
    (measurable_const.mul ((τ_meas hn h r t).comp measurable_snd)).div_const _
  have hs (t) : Measurable (scaled B r G t) :=
    hm.comp (((τ_meas hn h r t).comp measurable_snd).prodMk measurable_fst)
  have hh := scale hs ha (.of_forall fun p => τ_rate hn h r p.2) he
  rw [← standard_scale hn]
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  congr 1
  funext p
  have H := h.regular (speed_pos hn) r p.2
  have hp : 0 < τ n B r t p.2 := by
    rw [τ,max_eq_left ht.le]
    simpa [clock,H.zero] using H.increasing le_rfl ht
  rw [scaled,smul_smul]
  congr 1
  unfold A
  field_simp

theorem wind_limits (hn : 2 ≤ n) (h : Driver Q B) (r : ℝ) (hg : Measurable G)
    (ha : ∀ᵐ x ∂P, Pinned.Good z (G x))
    (hl : Tendsto (fun t => P.toProbabilityMeasure.map (fun x => t⁻¹ • angle G t x))
      atTop (𝓝 (limitLaw n))) :
    let Z := process B r G
    Tendsto (fun t => (P.prod Q).toProbabilityMeasure.map
        (fun p => (τ n B r t p.2)⁻¹ • wind Z t p)) atTop (𝓝 (limitLaw n)) ∧
    Tendsto (fun t => (P.prod Q).toProbabilityMeasure.map
        (fun p => (2 / log t) • wind Z t p)) atTop (𝓝 (standard n)) := by
  obtain ⟨h₁,h₂⟩ := limits hn h r hg hl
  refine ⟨h₁.congr' ?_,h₂.congr' ?_⟩ <;>
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht <;>
    apply Subtype.ext <;> apply Measure.map_congr <;>
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha] with p hp <;>
    simp only [scaled,winding hn h (p := p) hp r ht]

end FlagAreas.Euclidean
