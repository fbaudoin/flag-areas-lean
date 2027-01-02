module

public import FlagAreas.SkewProduct.Universal
public import FlagAreas.Area.Slutsky

/-! Section 5. The winding limit with the initial arguments retained. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {ℱ : Filtration ℝ≥0 m} {Z : ℝ → Ω → Row n} {b : ℝ} {z : Row n}

/-- Any deterministic choice of starting angles gives the same limit.
The generator uses the squared speed, so no sign hypothesis is needed. -/
theorem Diffusion.winding_limit (hn : 2 ≤ n) (p : Diffusion b P ℱ Z)
    (hi : ∀ᵐ w ∂(P : Measure Ω), Z 0 w = z) (hne : ∀ j, z j ≠ 0) (a : State n) :
    Tendsto (fun t : ℝ => P.map (fun w => t⁻¹ • (a + wind Z t w)))
      atTop (𝓝 (limitLaw n)) := by
  obtain ⟨w,hw,hp⟩ := (hi.and p.paths).exists
  have hz : OnSphere z := hw ▸ hp.2 0 le_rfl
  obtain ⟨Q,𝒢,Y,q,hq,_,hl⟩ := sphere_diffusion hn b z hz hne
  have he := q.law p (by
    rw [Measure.map_congr (show Y 0 =ᵐ[(Q : Measure _)] fun _ => z from hq.mono fun _ h => h.1),
      Measure.map_congr (show Z 0 =ᵐ[(P : Measure _)] fun _ => z from hi)]
    simp)
  have hm (t : ℝ) : Measurable (wind Z t) :=
    wind_measurable t fun s hs j => (measurable_pi_apply j).comp (p.meas hs.1)
  apply Area.transfer_limit P (Y := fun t w => t⁻¹ • (a + wind Z t w)) (X := fun t w => t⁻¹ • wind Z t w)
    (fun t => (hm t).const_smul t⁻¹) (fun t _ => (((measurable_const (a := a)).add (hm t)).const_smul t⁻¹).aemeasurable)
  · refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    let s : ℝ≥0 := ⟨t,ht⟩
    let F (u : ℝ≥0 → Row n) := t⁻¹ • liftTrace u s
    have hf : Measurable F := ((measurable_pi_apply s).comp (lift_meas (n := n))).const_smul t⁻¹
    apply Subtype.ext
    have e := congrArg (Measure.map F) he
    rw [Measure.map_map hf q.toMoments.trace_meas,Measure.map_map hf p.toMoments.trace_meas] at e
    refine Eq.trans (Measure.map_congr ?_) (e.trans (Measure.map_congr ?_))
    · exact .of_forall fun x => congrArg (fun v : State n => t⁻¹ • v) (lift_trace Y x s).symm
    · exact .of_forall fun x => congrArg (fun v : State n => t⁻¹ • v) (lift_trace Z x s)
  intro j
  simp only [smul_add,PiLp.add_apply,add_sub_cancel_right,PiLp.smul_apply,smul_eq_mul]
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have H : Tendsto (fun t : ℝ => ‖t⁻¹ * a j‖) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (a j)).norm
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [H.eventually (gt_mem_nhds hε)] with t ht
  simp only [sub_zero,not_le.mpr ht,Set.ofPred_false,measureReal_empty]

end FlagAreas.Berger
