module

public import FlagAreas.Lamperti.Canonical
public import FlagAreas.Berger.LiftLaw

/-! Winding limits independent of the choice of Brownian probability space. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Clock
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Lamperti

open FlagAreas.Euclidean
open scoped ComplexConjugate

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}
    {r t s a : ℝ} {z : Row n} {G : Ω → Pinned.Path n}

open Uniqueness (slice slice_pi generate)

namespace Brownian

variable {Z : ℝ → Ω → Row n} {W : ℝ → Γ → Row n} {A : Set Ω} {D : Set Γ}

variable {F : Ω → Path n} {H : Γ → Path n}

theorem Version.push_stat (h : Version P Z F) (ht : 0 ≤ t)
    (f : ℝ → State n → State n) (hf : Measurable (Function.uncurry f)) :
    P.map (fun w => f (inverseSquare Z t w) (wind Z t w)) =
      (P.map F).map (fun γ => f (duration t γ) (liftTrace (read γ) t.toNNReal)) := by
  have hm := (measurable_pi_apply t.toNNReal).comp (lift_meas.comp (read_meas (n := n)))
  rw [Measure.map_map (show Measurable (fun γ : Path n =>
      f (duration t γ) (liftTrace (read γ) t.toNNReal)) from
    hf.comp ((duration_meas t).prodMk hm)) h.meas]
  apply Measure.map_congr
  filter_upwards [h.duration_eq,h.eq] with w hw hw'
  have he : read (F w) = tracePath Z w := funext hw'
  simp only [Function.comp_apply,hw t ht,he,lift_trace,Real.coe_toNNReal _ ht]

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem stat (p : Brownian P Z z) (q : Brownian Q W z) (ht : 0 ≤ t)
    (f : ℝ → State n → State n) (hf : Measurable (Function.uncurry f)) :
    P.toProbabilityMeasure.map (fun w => f (inverseSquare Z t w) (wind Z t w)) =
    Q.toProbabilityMeasure.map (fun w => f (inverseSquare W t w) (wind W t w)) := by
  obtain ⟨F,hF⟩ := p.version
  obtain ⟨H,hH⟩ := q.version
  apply Subtype.ext
  change P.map _ = Q.map _
  rw [hF.push_stat ht f hf,hH.push_stat ht f hf,p.path_law q hF hH]

structure Windings (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ → Ω → Row n) : Prop where
  paths : ∀ᵐ w ∂P, (∀ t, 0 ≤ t → ∀ i, Z t w i ≠ 0) ∧
    ContinuousOn (fun t => wind Z t w) (Ici 0) ∧
    Tendsto (fun t => inverseSquare Z t w / log t) atTop (𝓝 (2*Euclidean.speed n)⁻¹)
  random_limit : Tendsto (fun t => P.toProbabilityMeasure.map
    (fun w => (inverseSquare Z t w)⁻¹ • wind Z t w)) atTop (𝓝 (limitLaw n))
  log_limit : Tendsto (fun t => P.toProbabilityMeasure.map
    (fun w => (2 / log t) • wind Z t w)) atTop (𝓝 (standard n))

theorem Windings.typical_ae (p : Windings P Z) (h : Version P Z F) :
    ∀ᵐ γ ∂P.map F, typical γ := by
  rw [ae_map_iff h.meas.aemeasurable typical_meas]
  filter_upwards [p.paths,h.duration_eq,h.eq] with w hw hd he
  refine ⟨fun t i => by rw [he];exact hw.1 _ t.val_nonneg i,?_⟩
  have hq : Tendsto (fun q : ℚ => (q:ℝ)) atTop atTop :=
    tendsto_ratCast_atTop_iff.mpr tendsto_id
  refine (hw.2.2.comp hq).congr' ?_
  filter_upwards [hq.eventually (eventually_ge_atTop (0:ℝ))] with q hq'
  simp only [Function.comp_apply,hd q hq']

theorem transfer (hn : 2 ≤ n) (p : Brownian P Z z) (q : Brownian Q W z)
    (h : Windings P Z) : Windings Q W := by
  constructor
  · obtain ⟨F,hF⟩ := p.version
    obtain ⟨H,hH⟩ := q.version
    have H' := h.typical_ae hF
    rw [p.path_law q hF hH,ae_map_iff hH.meas.aemeasurable typical_meas] at H'
    filter_upwards [H',hH.duration_eq,hH.eq,q.paths] with w hw hd he hp
    have hz (t : ℝ) (ht : 0 ≤ t) (i : Fin n) : W t w i ≠ 0 := by
      simpa only [he,Real.coe_toNNReal _ ht] using hw.1 t.toNNReal i
    refine ⟨hz,wind_continuous w (fun j => (continuous_apply j).comp_continuousOn hp.2) hz,
      (hw.limit hn).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [hd t ht]
  · refine h.random_limit.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact p.stat q ht (fun u x => u⁻¹ • x) (measurable_fst.inv.smul measurable_snd)
  refine h.log_limit.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact p.stat q ht (fun _ x => (2 / log t) • x) (by unfold Function.uncurry;fun_prop)

theorem windings (p : Brownian P Z z) (hn : 2 ≤ n) (hne : ∀ i, z i ≠ 0) : Windings P Z := by
  obtain ⟨Q,ℱ,X,G,B,r,u,_,_,_,_,q,h⟩ := skew_brownian hn hne
  refine transfer hn q p ⟨?_,h.random_limit.congr' ?_,h.log_limit⟩
  · filter_upwards [h.paths] with w hw
    have hz := fun t (_ : 0 ≤ t) => hw.2.2.1 t
    refine ⟨hz,wind_continuous w
      (fun j => ((continuous_apply j).comp hw.2.1).continuousOn) hz,
      hw.2.2.2.2.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [hw.2.2.2.1 t ht]
    rfl
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  apply Subtype.ext
  change ((Q : Measure (Construction.Sample n)).prod wiener).map _ = ((Q : Measure (Construction.Sample n)).prod wiener).map _
  apply Measure.map_congr
  filter_upwards [h.paths] with w hw
  rw [hw.2.2.2.1 t ht]
  rfl

end Brownian

end FlagAreas.Lamperti
