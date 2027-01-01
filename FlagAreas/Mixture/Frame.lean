module

public import FlagAreas.Normal.Entrance

/-! Independent random initial frames for right-increment unitary motion. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Mixture

open FlagAreas.Normal FlagAreas.Construction FlagAreas.SkewProduct

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable {μ : Measure (Frame n)} {D : Directions n}

def shifted (V : Frame n) (U : ℝ → Ω → Frame n) (t : ℝ) (x : Ω) := V * U t x

def motion (U : ℝ → Ω → Frame n) (t : ℝ) (z : Frame n × Ω) := z.1 * U t z.2

def enlarged (n : ℕ) (ℱ : Filtration ℝ≥0 m) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Frame n × Ω)) :=
  together ⊤ ℱ

theorem times_meas {Y : Ω → Frame n} (h : ∀ i j, Measurable (fun x => Y x i j))
    (i j : Fin n) : Measurable (fun z : Frame n × Ω => (z.1 * Y z.2 : Frame n) i j) := by
  change Measurable (fun z : Frame n × Ω => ((z.1 : Mat n) * Y z.2) i j)
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun k _ =>
    (((continuous_subtypeVal.matrix_elem i k).measurable.comp measurable_fst).mul
      ((h k j).comp measurable_snd))

theorem shifted_cont (V : Frame n) (p : ContinuousFrame P ℱ U) :
    ContinuousFrame P ℱ (shifted V U) := by
  have H {Y : Ω → Frame n} (h : ∀ i j, Measurable (fun x => Y x i j)) (i j : Fin n) :=
    (times_meas (Y := Y) h i j).comp (measurable_const (a := V) |>.prodMk measurable_id)
  constructor
  · intro t i j
    have he := p.entry t
    let _ := ℱ t
    exact (times_meas (Y := U t) he i j).comp
      ((measurable_const (a := V)).prodMk measurable_id)
  · exact fun t ht => H (Y := U t) (p.negative t ht)
  exact p.paths.mono fun _ hx => continuousOn_const.mul hx

theorem motion_cont (μ : Measure (Frame n)) [IsProbabilityMeasure μ]
    (p : ContinuousFrame P ℱ U) : ContinuousFrame (μ.prod P) (enlarged n ℱ) (motion U) := by
  refine ⟨fun t => @times_meas n Ω (ℱ t) (U t) (p.entry t),
    fun t ht => times_meas (Y := U t) (p.negative t ht),?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae p.paths] with z hz
  exact continuousOn_const.mul hz

theorem move_op (D : Directions n) (F : Mat n → ℂ) (V W : Frame n) :
    matrixOperator D (Affine.move F V) W = matrixOperator D F (V * W) := by
  simp [matrixOperator,Affine.move,flow,mul_assoc]

theorem shifted_problem (V : Frame n) (hp : MatrixProblem D P ℱ U) :
    MatrixProblem D P ℱ (shifted V U) := by
  intro F hf
  apply (hp _ (Affine.move_smooth hf V)).congr
  exact .of_forall fun x t _ => ⟨rfl,move_op D F V (U t x)⟩

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

theorem motion_int (p : ContinuousFrame P ℱ U) {f : Frame n → ℂ}
    (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun z => f (motion U t z)) (μ.prod P) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have H := hf.measurable.comp (observed (motion_cont μ p) ht)
  exact (integrable_const C).mono' H.aestronglyMeasurable (.of_forall fun _ => hC _ trivial)

theorem motion_problem (μ : Measure (Frame n)) [IsProbabilityMeasure μ]
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hc : ∀ x, ContinuousOn (fun t => U t x) (Ici 0)) :
    MatrixProblem D (μ.prod P) (enlarged n ℱ) (motion U) := by
  intro F hf
  let f (V : Frame n) := F V
  let g := matrixOperator D F
  have cf : Continuous f := hf.continuous.comp continuous_subtypeVal
  have cg : Continuous g := matrixOperator_continuous D hf
  apply Fair.localTest
  refine SkewProduct.fair (frame_regular (motion_cont μ p))
    (fun z => continuousOn_const.mul (hc z.2)) cf cg ?_
  intro s A ha t ht
  apply other_deriv (f := fun a z => f (motion U a z))
    (g := fun a z => g (motion U a z)) ((enlarged n ℱ).le _ _ ha) ht
    (fun a ha => motion_int p cf (s.val_nonneg.trans ha.le))
    (fun a ha => motion_int p cg (s.val_nonneg.trans ha.le))
  · obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cg.continuousOn
    exact ⟨C,fun _ _ _ => hC _ trivial⟩
  intro V a hsa
  have he : MeasurableSet[ℱ (s:ℝ).toNNReal] {x | (V,x) ∈ A} := by
    rw [Real.toNNReal_coe]
    let _ := ℱ s
    exact measurable_prodMk_left ha
  exact Uniqueness.event_deriv (shifted_problem V hp F hf)
    ((shifted_cont V p).bounded D hf) s.val_nonneg he hsa

omit [IsProbabilityMeasure μ] in
theorem motion_initial (h : ∀ᵐ x ∂P, U 0 x = 1) :
    (μ.prod P).map (motion U 0) = μ := by
  have H : motion U 0 =ᵐ[μ.prod P] Prod.fst := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with z hz
    simp only [motion,hz,mul_one]
  rw [Measure.map_congr H,Measure.map_fst_prod,measure_univ,one_smul]

end FlagAreas.Mixture
