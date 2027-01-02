module

public import FlagAreas.Transport.Compensation

/-! Horizontal equations under phases observed at time zero. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Transport

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

open PathArea Construction.Dyadic Construction FlagAreas.Normal Symmetry
variable {F G : Frame n → ℂ} {D : Directions n} {Z : Ω → Torus n}

def rotate (Z : Ω → Torus n) (U : ℝ → Ω → Frame n) (t : ℝ) (x : Ω) :=
  twist U (Z x) t x

theorem gauge_borel [NeZero n] : Measurable (gauge (n := n)) := by
  let f (z : Torus n) := fun j => (z j : ℂ)
  have hc : Continuous f := continuous_pi fun j => continuous_subtypeVal.comp (continuous_apply j)
  have hi : Function.Injective f :=
    fun _ _ h => funext fun j => Subtype.ext (congrFun h j)
  exact (hc.isClosedEmbedding hi).measurableEmbedding.measurable_comp_iff.mp
    (Measurable.of_eval fun j => gauge_meas j)

omit [IsProbabilityMeasure P] in
theorem rotated (p : ContinuousFrame P ℱ U) (hz : Measurable[ℱ 0] Z) :
    ContinuousFrame P ℱ (rotate Z U) := by
  have H (j : Fin n) : Measurable[ℱ 0] (fun x => (Z x j : ℂ)) :=
    (show Continuous (fun z : Torus n => (z j : ℂ)) from
      continuous_subtypeVal.comp (continuous_apply j)).measurable.comp hz
  constructor
  · intro t i j
    simp only [rotate,twist,rotate_entry]
    exact (p.entry t i j).mul ((H j).mono (ℱ.mono bot_le) le_rfl)
  · intro t ht i j
    simp only [rotate,twist,rotate_entry]
    exact (p.negative t ht i j).mul ((H j).mono (ℱ.le _) le_rfl)
  exact p.paths.mono fun _ hx => hx.mul continuousOn_const

omit m in
theorem cost_cont (hf : Continuous F) (hg : Continuous G) {x : Ω}
    (hx : ContinuousOn (fun t => U t x) (Ici 0)) (t : ℝ≥0) :
    Continuous (fun z => cost (twist U z) F G t x) := by
  have hc : Continuous (fun r : ℝ => U (max r 0) x) :=
    hx.comp_continuous (by fun_prop) (fun r => le_max_right _ _)
  refine (hf.comp (continuous_const.mul phase_continuous)).sub ?_
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z r => G (twist U z (max r 0) x))
    (hg.comp ((hc.comp continuous_snd).mul (phase_continuous.comp continuous_fst))) 0 t


theorem rotate_problem (p : ContinuousFrame P ℱ U) (h : MatrixProblem D P ℱ U)
    (hd : D = direction ∨ D = horizontalDir) (hz : Measurable[ℱ 0] Z) :
    MatrixProblem D P ℱ (rotate Z U) := by
  intro φ hφ
  let f (V : Frame n) := φ V
  let g := matrixOperator D φ
  have hf : Continuous f := hφ.continuous.comp continuous_subtypeVal
  have hg : Continuous g := matrixOperator_continuous D hφ
  apply local_of_cost (rotated p hz) hf hg
  intro s t hst A ha
  let Y (z : Torus n) := A.indicator (fun x =>
    cost (twist U z) f g t x - cost (twist U z) f g s x)
  have hA := ℱ.le _ _ ha
  have hy (z : Torus n) : Integrable (Y z) P ∧ ∀ e : Set Ω, MeasurableSet[ℱ (s:ℝ).toNNReal] e →
      ∫ x in e, Y z x ∂P = 0 := by
    have l := twist_problem hd h z φ hφ
    have b := (twist_frame p z).bounded D hφ
    have H (r : ℝ≥0) : Integrable (cost (twist U z) f g r) P := (l.mean b r).1
    refine ⟨((H t).sub (H s)).indicator hA,fun e he => ?_⟩
    unfold Y
    rw [setIntegral_indicator hA,integral_sub (H t).integrableOn (H s).integrableOn,
      sub_eq_zero]
    exact Uniqueness.event_mean l b (s := (s:ℝ)) s.val_nonneg
      (he.inter (by rw [Real.toNNReal_coe];exact ha)) hst
  have hc : ∀ᵐ x ∂P, Continuous (fun z => Y z x) := by
    filter_upwards [p.paths] with x hx
    by_cases h : x ∈ A
    · simp only [Y,indicator_of_mem h]
      exact (cost_cont hf hg hx t).sub (cost_cont hf hg hx s)
    simp only [Y,indicator_of_notMem h]
    exact continuous_const
  obtain ⟨C,hC,hc'⟩ := cost_bound (Ω := Ω) hf hg t
  obtain ⟨B,hB,hb⟩ := cost_bound (Ω := Ω) hf hg s
  have H : ∀ᵐ x ∂P, ∀ z, ‖Y z x‖ ≤ C+B := by
    refine .of_forall fun x z => ?_
    by_cases h : x ∈ A
    · simp only [Y,indicator_of_mem h]
      exact (norm_sub_le _ _).trans (add_le_add (hc' _ _) (hb _ _))
    simp only [Y,indicator_of_notMem h,norm_zero]
    positivity
  have hm : StronglyMeasurable[ℱ (s:ℝ).toNNReal] Z :=
    hz.stronglyMeasurable.mono (ℱ.mono bot_le)
  rw [← integral_indicator hA]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (freeze (s := (s:ℝ)) (Y := Y) hy hc H hm).2
  by_cases hx : x ∈ A
  · simp only [Y,indicator_of_mem hx]
    simp only [cost,compensated,accumulated,rotate]
  simp only [Y,indicator_of_notMem hx]

end FlagAreas.Transport
