module

public import FlagAreas.Affine.Local

/-! Left multiplication preserves phase invariance. The full matrix generator
commutes with left multiplication and with right translation. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Construction
open scoped NNReal Matrix.Norms.Operator BigOperators ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Affine

open FlagAreas.Uniqueness

variable {n : ℕ} {r : Fin n} {F : Mat n → ℂ}
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t : ℝ} {A : Set Ω}

def move (F : Mat n → ℂ) (W : Frame n) (M : Mat n) := F ((W : Mat n) * M)

theorem move_smooth (hF : ContDiff ℝ 2 F) (W : Frame n) :
    ContDiff ℝ 2 (move F W) := hF.comp (contDiff_const.mul contDiff_id)

theorem invariant.move (hi : invariant F) (W : Frame n) : invariant (Affine.move F W) := by
  intro V Z he
  apply hi (W * V) (W * Z)
  obtain ⟨d,hd,h⟩ := (flag_eq_iff _ _).mp he
  apply (flag_eq_iff _ _).mpr
  refine ⟨d,hd,fun i j => ?_⟩
  change ((W : Mat n) * (Z : Mat n)) i j = ((W : Mat n) * (V : Mat n)) i j * d j
  simp only [Matrix.mul_apply,h,Finset.sum_mul,mul_assoc]

theorem move_op (F : Mat n → ℂ) (W V : Frame n) :
    matrixOperator direction (move F W) V = matrixOperator direction F (W * V) := by
  simp [matrixOperator,move,flow,mul_assoc]

variable [IsProbabilityMeasure P]

def mean (P : Measure Ω) (U : ℝ → Ω → Frame n) (A : Set Ω) (s : ℝ)
    (F : Mat n → ℂ) (L : ℂ →L[ℝ] ℝ) (t : ℝ) (W : Frame n) :=
  ∫ x in A, L (move F W (U (t+s) x)) ∂P

theorem mean_cont (p : ContinuousFrame P ℱ U) (hs : 0 ≤ s)
    (hF : ContDiff ℝ 2 F) (L : ℂ →L[ℝ] ℝ) :
    ContinuousOn (Function.uncurry (mean P U A s F L)) (Ici 0 ×ˢ univ) := by
  have hc : Continuous (fun W : Frame n × Frame n =>
      L (F ((W.2 : Mat n) * W.1))) :=
    L.continuous.comp (hF.continuous.comp
      ((continuous_subtypeVal.comp continuous_snd).mul (continuous_subtypeVal.comp continuous_fst)))
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hfc (E : Type) [MetricSpace E] : FirstCountableTopology E := inferInstance
  have : FirstCountableTopology (Frame n) := hfc (Frame n)
  refine continuousOn_of_dominated (μ := P.restrict A) (bound := fun _ => M)
    (F := fun z : ℝ × Frame n => fun x => L (move F z.2 (U (z.1+s) x)))
    (fun z hz => ?_) (fun z _ => ae_of_all _ fun x => hM (U (z.1+s) x,z.2) (mem_univ _))
    (integrable_const _) ?_
  · exact (L.continuous.measurable.comp (p.eval _ (add_nonneg hz.1 hs)
      (move_smooth hF z.2).continuous)).aestronglyMeasurable
  · filter_upwards [ae_restrict_of_ae p.paths] with x hx
    have hmap : MapsTo (fun z : ℝ × Frame n => z.1 + s) (Ici 0 ×ˢ univ) (Ici 0) :=
      fun z hz => add_nonneg hz.1 hs
    exact hc.comp_continuousOn ((hx.comp
      (continuous_fst.add continuous_const).continuousOn hmap).prodMk continuous_snd.continuousOn)

theorem mean_deriv (p : ContinuousFrame P ℱ U) (problem : Problem P ℱ U)
    (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s.toNNReal] A) (ht : 0 < t) (hiF : invariant F)
    (hF : ContDiff ℝ 2 F) (L : ℂ →L[ℝ] ℝ) (W : Frame n) :
    HasDerivAt (fun r => mean P U A s F L r W)
      (∫ x in A, L (matrixOperator direction (move F W) (U (t+s) x)) ∂P) t := by
  have H := move_smooth hF W
  have hd := event_deriv (problem _ H (hiF.move W)) (p.bounded direction H) hs hA
    (show s < t+s by linarith)
  have he := L.hasFDerivAt.comp_hasDerivAt (t+s) hd
  have hu := he.scomp t ((hasDerivAt_id' t).add_const s)
  have hi : Integrable (fun x => matrixOperator direction (move F W) (U (t+s) x)) P := by
    simp_rw [matrixOperator_eq direction H]
    exact obs_int p (extendedOperator_continuous direction H) (add_nonneg ht.le hs)
  rw [L.integral_comp_comm hi.restrict]
  rw [one_smul] at hu
  apply hu.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with r hr
  exact L.integral_comp_comm (obs_int p H.continuous (add_nonneg hr.le hs)).restrict

theorem evolution [NeZero n] (p : ContinuousFrame P ℱ U) (hp : Problem P ℱ U)
    (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s.toNNReal] A)
    (hF : ContDiff ℝ 2 F) (hiF : invariant F) (L : ℂ →L[ℝ] ℝ) :
    Evolution (jump direction_skew) (mean P U A s F L) := by
  refine ⟨mean_cont p hs hF L,fun t ht W => ⟨_,mean_deriv p hp hs hA ht hiF hF L W,?_⟩⟩
  intro ε hε
  have H := move_smooth hF W
  have hr := add_nonneg ht.le hs
  have hi (V : Frame n) : Integrable (fun x => L (move F V (U (t+s) x))) P :=
    L.integrable_comp (obs_int p (move_smooth hF V).continuous hr)
  have hg : Integrable (fun x => L (matrixOperator direction (move F W) (U (t+s) x))) P := by
    simp_rw [matrixOperator_eq direction H]
    exact L.integrable_comp (obs_int p (extendedOperator_continuous direction H) hr)
  filter_upwards [pair_accuracy direction_skew (F := fun z => F (z.2 * z.1))
    (hF.comp (contDiff_snd.mul contDiff_fst)) L hε] with k hk
  apply averaged (fun i => hi (jump direction_skew k W i)) (hi W) hg hε
  intro x
  rw [move_op,← Symmetry.full_translate hF]
  exact hk (U (t+s) x) W


end FlagAreas.Affine
