module

public import FlagAreas.JacobiProcess.Law
public import FlagAreas.Normal.Grid

/-! The transition rule at arbitrary finite stopping times. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}


open FlagAreas.Construction
open scoped NNReal
open SimplexJacobi (raw raw_cont)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Point n} {z : Point n}
open FlagAreas.Normal (Known tick tick_nonneg grid_limit rounded rounded_meas tick_limit)
variable {τ : Ω → ℝ≥0} {A : Set Ω}

omit [IsProbabilityMeasure P] in
theorem Motion.stopped_meas (p : Motion P ℱ X u z) (hτ : Known ℱ τ univ) (ht : 0 ≤ t) :
    AEMeasurable (fun x => X (τ x+t) x) P := by
  apply aemeasurable_of_tendsto_metrizable_ae' (f := fun k x => X (rounded τ k x+t) x)
    (fun k => (rounded_meas hτ (f := fun s => X (s+t))
      (fun _ hs => p.meas (add_nonneg hs ht)) k).aemeasurable)
  filter_upwards with x
  apply (p.paths x (τ x+t) (add_nonneg (τ x).val_nonneg ht)).tendsto.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨(tick_limit (τ x)).add_const t,
    .of_forall fun _ => add_nonneg (tick_nonneg _ _) ht⟩

theorem Motion.stopped_mode (p : Motion P ℱ X u z) (hτ : Known ℱ τ univ)
    (ha : Known ℱ τ A) (ht : 0 ≤ t) (i : Index n) :
    ∫ x in A, raw u i (X (τ x+t) x).val ∂P =
      Real.exp (-SimplexJacobi.loss u (degree i)*t) * ∫ x in A, raw u i (X (τ x) x).val ∂P := by
  let c := Real.exp (-SimplexJacobi.loss u (degree i)*t)
  let g := obs (raw u i)
  let f (w : Point n) := (c:ℂ) * g w
  have hg : Continuous g := obs_cont (SimplexJacobi.raw_poly u i)
  have hf : Continuous f := continuous_const.mul hg
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have H := grid_limit hτ ha (P := P) (f := fun s x => g (X (s+t) x))
    (fun s hs => hg.measurable.comp (p.meas (add_nonneg hs ht)))
    (fun _ _ _ => hC _ trivial)
    (.of_forall fun x => hg.comp_continuousOn
      ((p.paths x).comp (f := fun s => s+t) (by fun_prop) fun _ hs => add_nonneg hs ht))
  have K := grid_limit hτ ha (P := P) (f := fun s x => f (X s x))
    (fun s hs => hf.measurable.comp (p.meas hs))
    (fun _ _ _ => hD _ trivial) (.of_forall fun x => hf.comp_continuousOn (p.paths x))
  have J : (∫ x in A, g (X (τ x+t) x) ∂P) = ∫ x in A, f (X (τ x) x) ∂P := by
    apply tendsto_nhds_unique H
    refine K.congr (fun k => tsum_congr fun j => ?_)
    have e := p.problem.mode (ha.slice k j) (t := tick k j+t)
      (by rw [Real.coe_toNNReal _ (tick_nonneg k j)]; exact le_add_of_nonneg_right ht) i
    rw [Real.coe_toNNReal _ (tick_nonneg k j),add_sub_cancel_left] at e
    simp only [f,g,obs,integral_const_mul,integral_complex_ofReal,e,c,Complex.ofReal_mul]
  simpa only [f,g,obs,integral_const_mul,integral_complex_ofReal,c,← Complex.ofReal_mul,
    Complex.ofReal_inj] using J

theorem Motion.strong_transition (p : Motion P ℱ X u z) (hτ : Known ℱ τ univ)
    (ha : Known ℱ τ A) (ht : 0 ≤ t) :
    (P.restrict A).map (fun x => X (τ x+t) x) =
      (((P.restrict A).map (fun x => X (τ x) x)).compProd (kernel u z t)).snd := by
  have hm : AEMeasurable (fun x => X (τ x) x) P := by
    simpa using p.stopped_meas hτ (le_refl 0)
  apply determine u
  intro i
  have hc : Continuous (fun w : Point n => raw u i w.val) := (raw_cont u i).comp continuous_subtypeVal
  rw [propagated u z _ ht,
    integral_map (p.stopped_meas hτ ht).restrict hc.aestronglyMeasurable,
    integral_map hm.restrict hc.aestronglyMeasurable]
  exact p.stopped_mode hτ ha ht i

end FlagAreas.JacobiProcess
