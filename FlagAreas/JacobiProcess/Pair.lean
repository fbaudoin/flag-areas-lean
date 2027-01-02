module

public import FlagAreas.JacobiProcess.Determine

/-! Conditional and joint laws at two times on the raw path space. -/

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
variable {z : Point n} {P : Measure (Raw ℝ (Point n))} [IsProbabilityMeasure P]

theorem conditional (h : Skeleton.Law (kernel u z) z P) {s : ℝ≥0} (ht : (s:ℝ) ≤ t)
    {A : Set (Raw ℝ (Point n))} (ha : MeasurableSet[history P s] A) :
    (P.restrict A).map (Raw.eval t) =
      (((P.restrict A).map (Raw.eval (s:ℝ))).compProd (kernel u z (t-s))).snd := by
  apply determine u
  intro τ
  let F (w : Point n) := raw u τ w.val
  have hc : Continuous F := (raw_cont u τ).comp continuous_subtypeVal
  rw [integral_map (Raw.continuous_eval t).measurable.aemeasurable hc.aestronglyMeasurable,
    Measure.snd,integral_map measurable_snd.aemeasurable hc.aestronglyMeasurable,
    Measure.integral_compProd]
  · have H := h.on_event (mode u z τ) ht ha
    simp only [F,(mode u z τ).action _ (sub_nonneg.mpr ht)]
    rw [integral_map (Raw.continuous_eval (s:ℝ)).measurable.aemeasurable
      (show AEStronglyMeasurable (fun w : Point n =>
        Real.exp (-SimplexJacobi.loss u (degree τ)*(t-s)) * raw u τ w.val) _ by
          exact (continuous_const.mul hc).aestronglyMeasurable)]
    exact H
  exact (hc.comp continuous_snd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem joint (h : Skeleton.Law (kernel u z) z P) (hs : 0 ≤ s) (ht : s ≤ t) :
    P.map (fun p => (Raw.eval s p, Raw.eval t p)) =
      (P.map (Raw.eval s)).compProd (kernel u z (t-s)) := by
  apply Measure.ext_prod
  intro B D hb hd
  have hm : Measurable[history P ⟨s,hs⟩] (Raw.eval s) := by
    refine @measurable_of_isClosed (Point n) _ _ _ _ (history P ⟨s,hs⟩) (Raw.eval s) ?_
    intro A hA
    refine MeasurableSpace.measurableSet_generateFrom (s := events P s) ?_
    refine ⟨(Raw.continuous_eval s).measurable hA.measurableSet,
      fun n x => (thickenedIndicator (mesh_pos n) A (Raw.eval s x) : ℝ), fun n => ?_, ?_⟩
    · refine ⟨NNReal.continuous_coe.comp
        ((thickenedIndicator (mesh_pos n) A).continuous.comp (Raw.continuous_eval s)),
        fun x => ?_, fun x y he => by dsimp only; rw [he s ⟨hs,le_rfl⟩]⟩
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      exact thickenedIndicator_le_one _ _ _
    · filter_upwards with x
      have hh := tendsto_pi_nhds.mp
        (thickenedIndicator_tendsto_indicator_closure mesh_pos mesh_zero A) (Raw.eval s x)
      rw [hA.closure_eq] at hh
      by_cases hy : Raw.eval s x ∈ A <;>
        simpa [hy, Function.comp_def] using (NNReal.continuous_coe.tendsto _).comp hh
  have H := conditional h (s := ⟨s,hs⟩) ht (hm hb)
  change (P.restrict (Raw.eval s ⁻¹' B)).map (Raw.eval t) = (((P.restrict (Raw.eval s ⁻¹' B)).map (Raw.eval s)).compProd (kernel u z (t-s))).snd at H
  have he := congrArg (fun μ : Measure (Point n) => μ D) H
  simp only [Measure.map_apply (Raw.continuous_eval t).measurable hd,Measure.restrict_apply
    ((Raw.continuous_eval t).measurable hd),Measure.snd_compProd] at he
  rw [Measure.map_apply (by fun_prop) (hb.prod hd),Measure.compProd_apply_prod hb hd]
  rw [← Measure.restrict_map (Raw.continuous_eval s).measurable hb,
    Measure.bind_apply hd (Kernel.measurable _).aemeasurable] at he
  rw [← he]
  congr 1
  ext p
  exact and_comm

end FlagAreas.JacobiProcess
