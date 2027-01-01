module

public import FlagAreas.Uniqueness.Event
public import FlagAreas.Uniqueness.Average
public import FlagAreas.Construction.Jump

/-! Right-translate a test to convert the forward equation into a backward equation. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Construction
open scoped NNReal Matrix.Norms.Operator BigOperators

@[expose] public noncomputable section

namespace FlagAreas.Uniqueness

variable {n : ℕ} {D : Directions n} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
    {U : ℝ → Ω → Frame n} {s t : ℝ} {A : Set Ω} {F : Mat n → ℂ}

def shifted (P : Measure Ω) (U : ℝ → Ω → Frame n) (A : Set Ω) (s : ℝ)
    (F : Mat n → ℂ) (L : ℂ →L[ℝ] ℝ) (t : ℝ) (W : Frame n) :=
  ∫ x in A, L (F ((U (t+s) x : Mat n) * W)) ∂P

def translate (F : Mat n → ℂ) (W : Frame n) (M : Mat n) := F (M * W)

omit [IsProbabilityMeasure P] in
theorem translate_smooth (hF : ContDiff ℝ 2 F) (W : Frame n) :
    ContDiff ℝ 2 (translate F W) := hF.comp (contDiff_id.mul contDiff_const)

theorem obs_int (p : ContinuousFrame P ℱ U) (hF : Continuous F)
    (ht : 0 ≤ t) : Integrable (fun x => F (U t x)) P := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (show Continuous (fun V : Frame n => F V) from hF.comp continuous_subtypeVal).continuousOn
  exact Integrable.of_bound (p.eval t ht hF).aestronglyMeasurable C
    (ae_of_all _ fun x => hC (U t x) (mem_univ _))

theorem shifted_cont (p : ContinuousFrame P ℱ U) (hs : 0 ≤ s)
    (hF : ContDiff ℝ 2 F) (L : ℂ →L[ℝ] ℝ) :
    ContinuousOn (Function.uncurry (shifted P U A s F L)) (Ici 0 ×ˢ univ) := by
  have hc : Continuous (fun W : Frame n × Frame n =>
      L (F ((W.1 : Mat n) * W.2))) :=
    L.continuous.comp (hF.continuous.comp
      ((continuous_subtypeVal.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)))
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hfc (E : Type) [MetricSpace E] : FirstCountableTopology E := inferInstance
  have : FirstCountableTopology (Frame n) := hfc (Frame n)
  refine continuousOn_of_dominated (μ := P.restrict A) (bound := fun _ => M)
    (F := fun z : ℝ × Frame n => fun x => L (F ((U (z.1+s) x : Mat n) * z.2)))
    (fun z hz => ?_) (fun z _ => ae_of_all _ fun x => hM (U (z.1+s) x,z.2) (mem_univ _))
    (integrable_const _) ?_
  · exact (L.continuous.measurable.comp (p.eval _ (add_nonneg hz.1 hs)
      (translate_smooth hF z.2).continuous)).aestronglyMeasurable
  · filter_upwards [ae_restrict_of_ae p.paths] with x hx
    have hmap : MapsTo (fun z : ℝ × Frame n => z.1 + s) (Ici 0 ×ˢ univ) (Ici 0) :=
      fun z hz => add_nonneg hz.1 hs
    exact hc.comp_continuousOn ((hx.comp
      (continuous_fst.add continuous_const).continuousOn hmap).prodMk continuous_snd.continuousOn)

theorem shifted_deriv (p : ContinuousFrame P ℱ U) (problem : MatrixProblem D P ℱ U)
    (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s.toNNReal] A) (ht : 0 < t)
    (hF : ContDiff ℝ 2 F) (L : ℂ →L[ℝ] ℝ) (W : Frame n) :
    HasDerivAt (fun r => shifted P U A s F L r W)
      (∫ x in A, L (matrixOperator D (translate F W) (U (t+s) x)) ∂P) t := by
  have H := translate_smooth hF W
  have hd := event_deriv (problem _ H) (p.bounded D H) hs hA
    (show s < t+s by linarith)
  have he := L.hasFDerivAt.comp_hasDerivAt (t+s) hd
  have hu := he.scomp t ((hasDerivAt_id' t).add_const s)
  have hi : Integrable (fun x => matrixOperator D (translate F W) (U (t+s) x)) P := by
    simp_rw [matrixOperator_eq D H]
    exact obs_int p (extendedOperator_continuous D H) (add_nonneg ht.le hs)
  rw [L.integral_comp_comm hi.restrict]
  rw [one_smul] at hu
  apply hu.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with r hr
  exact L.integral_comp_comm (obs_int p H.continuous (add_nonneg hr.le hs)).restrict

def leftJump (hD : ∀ i j, Skew (D i j)) (k : ℕ) (W : Frame n) (d : Choice n) :=
  jump hD k 1 d * W

theorem jump_assoc (hD : ∀ i j, Skew (D i j)) (k : ℕ) (W V : Frame n) (d : Choice n) :
    (V : Mat n) * leftJump hD k W d = (jump hD k V d : Mat n) * W := by
  change (V : Mat n) * ((jump hD k 1 d : Mat n) * W) = _
  simp [jump, flow, mul_assoc]

theorem shifted_error [NeZero n] (hD : ∀ i j, Skew (D i j))
    (p : ContinuousFrame P ℱ U) (hs : 0 ≤ s) (ht : 0 < t)
    (hF : ContDiff ℝ 2 F) (L : ℂ →L[ℝ] ℝ) (W : Frame n)
    {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : Accurate (jump hD k) (fun V => L (translate F W V))
      (fun V => L (matrixOperator D (translate F W) V)) (mesh k) ε) :
    |(𝔼 i, shifted P U A s F L t (leftJump hD k W i)) - shifted P U A s F L t W -
      mesh k * ∫ x in A, L (matrixOperator D (translate F W) (U (t+s) x)) ∂P| ≤ ε * mesh k := by
  have H := translate_smooth hF W
  have hr := add_nonneg ht.le hs
  have hi (V : Frame n) : Integrable
      (fun x => L (F ((U (t+s) x : Mat n) * V))) P :=
    L.integrable_comp (obs_int p (translate_smooth hF V).continuous hr)
  have hg : Integrable (fun x => L (matrixOperator D (translate F W) (U (t+s) x))) P := by
    simp_rw [matrixOperator_eq D H]
    exact L.integrable_comp (obs_int p (extendedOperator_continuous D H) hr)
  apply averaged (fun i => hi (leftJump hD k W i)) (hi W) hg hε
  intro x
  simp only [jump_assoc]
  exact hk (U (t+s) x)

theorem evolution [NeZero n] (hD : ∀ i j, Skew (D i j))
    (p : ContinuousFrame P ℱ U) (problem : MatrixProblem D P ℱ U)
    (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s.toNNReal] A)
    (hF : ContDiff ℝ 2 F) (L : ℂ →L[ℝ] ℝ) :
    Evolution (leftJump hD) (shifted P U A s F L) := by
  refine ⟨shifted_cont p hs hF L, fun t ht W => ⟨_,shifted_deriv p problem hs hA ht hF L W,?_⟩⟩
  intro ε hε
  filter_upwards [jump_consistent hD (translate_smooth hF W) L ε hε] with k hk
  exact shifted_error hD p hs ht hF L W hε hk

end FlagAreas.Uniqueness
