module

public import FlagAreas.Lamperti.Windings

/-! Spitzer's winding limit, including the planar case by projection from two complex dimensions. -/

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

def cauchy : ProbabilityMeasure ℝ := ⟨cauchyMeasure 0 1,inferInstance⟩

theorem standard_coord (i : Fin n) : (standard n).map (fun x => x i) = cauchy := by
  apply Subtype.ext
  change ((Measure.pi (fun _ : Fin n => cauchyMeasure 0 1)).map (WithLp.toLp 2)).map
    (fun x : State n => x i) = cauchyMeasure 0 1
  rw [Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable]
  exact (measurePreserving_eval (fun _ : Fin n => cauchyMeasure 0 1) i).map_eq

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem component (p : Brownian P Z z) (hn : 2 ≤ n) (hne : ∀ i, z i ≠ 0) (i : Fin n) :
    Tendsto (fun t => P.toProbabilityMeasure.map
      (fun w => (2 / log t) * wind Z t w i)) atTop (𝓝 cauchy) := by
  have H := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (p.windings hn hne).log_limit (f := fun x : State n => x i) (by fun_prop)
  rw [standard_coord] at H
  refine H.congr' ?_
  filter_upwards with t
  have hm : Measurable (fun w => (2 / log t) • wind Z t w) :=
    (wind_measurable (Z := Z) t fun s hs j => (measurable_pi_apply j).comp (p.obs s hs.1)).const_smul (2 / log t)
  apply Subtype.ext
  change (P.map (fun w => (2 / log t) • wind Z t w)).map (fun x : State n => x i) =
    P.map (fun w => (2 / log t) * wind Z t w i)
  rw [Measure.map_map (by fun_prop) hm]
  rfl

def pick (i : Fin n) (x : Row n) : Row 1 := fun _ => x i

theorem pick_law (i : Fin n) (v : ℝ≥0) : MeasurePreserving (pick i) (normal n v) (normal 1 v) := by
  have H := measurePreserving_eval (fun _ : Fin n => circular v) i
  have H' := measurePreserving_eval (fun _ : Fin 1 => circular v) 0
  let f (z : ℂ) : Row 1 := fun _ => z
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_id
  have he : f ∘ (fun x : Row 1 => x 0) = id := by
    funext x j
    rw [Subsingleton.elim j 0]
    rfl
  refine ⟨hf.comp H.measurable,?_⟩
  change (normal n v).map (f ∘ (fun x : Row n => x i)) = normal 1 v
  unfold normal
  rw [← Measure.map_map hf H.measurable,H.map_eq]
  have h : (circular v).map f = normal 1 v := by
    conv_lhs => rw [← H'.map_eq]
    rw [Measure.map_map hf H'.measurable,he,Measure.map_id]
    rfl
  exact h

omit [IsProbabilityMeasure P] in
theorem coordinate (p : Brownian P Z z) (i : Fin n) :
    Brownian P (fun t w => pick i (Z t w)) (pick i z) := by
  have hc : Continuous (pick i) := continuous_pi fun _ => continuous_apply i
  refine ⟨fun t ht => hc.measurable.comp (p.obs t ht),?_,?_,?_⟩
  · filter_upwards [p.paths] with w hw
    exact ⟨congrArg (pick i) hw.1,hc.comp_continuousOn hw.2⟩
  · intro s t hs ht
    exact (pick_law i _).fun_comp_hasLaw (p.law hs ht)
  intro s t hs ht
  exact (p.indep hs ht).comp hc.measurable
    (show Measurable (fun x : Icc 0 s → Row n => fun u => pick i (x u)) from
      Measurable.of_eval fun u => hc.measurable.comp (measurable_pi_apply u))



theorem one_law {Y : ℝ → Ω → Row 1} {V : ℝ → Γ → Row 1} {u : Row 1}
    (p : Brownian P Y u) (q : Brownian Q V u) (ht : 0 ≤ t) :
    P.toProbabilityMeasure.map (fun w => (2 / log t) * wind Y t w 0) =
    Q.toProbabilityMeasure.map (fun w => (2 / log t) * wind V t w 0) := by
  let f (x : ℝ≥0 → Row 1) := (2 / log t) * liftTrace x t.toNNReal 0
  have hm : Measurable f := measurable_const.mul
    ((show Measurable (fun z : State 1 => z 0) by fun_prop).comp
      ((measurable_pi_apply _).comp lift_meas))
  have H := congrArg (fun μ => Measure.map f μ) (p.trace_law q)
  rw [Measure.map_map hm p.trace_meas,Measure.map_map hm q.trace_meas] at H
  apply Subtype.ext
  simpa only [Function.comp_def,f,lift_trace,Real.coe_toNNReal _ ht] using! H

omit m in
theorem pick_wind (Z : ℝ → Ω → Row n) (i : Fin n) (w : Ω) (t : ℝ) :
    wind (fun s y => pick i (Z s y)) t w 0 = wind Z t w i := rfl

theorem project_two (p : Brownian P Z z) (i : Fin n) (hne : z i ≠ 0)
    {Y : ℝ → Γ → Row 2} (q : Brownian Q Y (fun _ => z i)) :
    Tendsto (fun t => P.toProbabilityMeasure.map
      (fun w => (2 / log t) * wind Z t w i)) atTop (𝓝 cauchy) := by
  refine (q.component le_rfl (fun _ => hne) 0).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simpa only [pick_wind] using one_law (q.coordinate 0) (p.coordinate i) ht

/-- Spitzer's theorem for a single coordinate. No condition on the other coordinates. -/
theorem spitzer (p : Brownian P Z z) (i : Fin n) (hne : z i ≠ 0) :
    Tendsto (fun t => P.toProbabilityMeasure.map
      (fun w => (2 / log t) * wind Z t w i)) atTop (𝓝 cauchy) := by
  let y : Row 2 := fun _ => z i
  have hy : ∀ j, y j ≠ 0 := fun _ => hne
  obtain ⟨Q,ℱ,X,G,B,r,u,_,_,_,_,q,_⟩ := skew_brownian le_rfl hy
  exact project_two p i hne q

end Brownian

end FlagAreas.Lamperti
