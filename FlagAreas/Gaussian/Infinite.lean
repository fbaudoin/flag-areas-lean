module

public import FlagAreas.Gaussian.JointLaw

/-! Conditional increments given all radial observations, including the future. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching FlagAreas.Geometry FlagAreas.Endpoint
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {f g : Ω → ℂ} {T : ℝ≥0}
    {B : Cov n} {τ : ℕ → ℝ≥0} {d : ℕ}

open ProbabilityTheory

variable [IsProbabilityMeasure P]


@[instance_reducible] def allHistory (Y : ℝ → Ω → Coord n) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom (piiUnionInter (slice Y) univ)

omit m in
theorem history_sub (Y : ℝ → Ω → Coord n) (T : ℝ≥0) : history Y T ≤ allHistory Y := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨J,_,f,hf,rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom ⟨J,fun _ _ => mem_univ _,f,hf,rfl⟩

theorem all_le (hy : Observed ℱ Y) : allHistory Y ≤ m := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨J,_,f,hf,rfl⟩
  exact ℱ.le _ _ (seen hy hf)

theorem extend_history (hy : Observed ℱ Y) (hi : Integrable f P)
    (h : ∀ S, T ≤ S → P[f | history Y S] =ᵐ[P] g) :
    P[f | allHistory Y] =ᵐ[P] g := by
  have H := h T le_rfl
  have hg : Integrable g P := integrable_condExp.congr H
  have hl := all_le hy
  have eq (S) (hs : T ≤ S) (E : Set Ω) (he : MeasurableSet[history Y S] E) :
      ∫ x in E, g x ∂P = ∫ x in E, f x ∂P := by
    rw [integral_congr_ae (ae_restrict_of_ae (h S hs).symm),
      setIntegral_condExp ((history_le hy S).trans (ℱ.le S)) hi he]
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hl hi (fun _ _ _ => hg.integrableOn) ?_ ?_
  · intro E he _
    refine MeasurableSpace.induction_on_inter (m := allHistory Y)
      (C := fun D _ => ∫ x in D, g x ∂P = ∫ x in D, f x ∂P) rfl
      (isPiSystem_piiUnionInter _ (slice_pi Y) _) ?_ ?_ ?_ ?_ E he
    · simp
    · rintro _ ⟨J,_,a,ha,rfl⟩
      exact eq (max T (J.sup id)) (le_max_left _ _) _
        (MeasurableSpace.measurableSet_generateFrom ⟨J,fun _ hj =>
          (Finset.le_sup (f := id) hj).trans (le_max_right _ _),a,ha,rfl⟩)
    · intro D hd ih
      have ha := eq T le_rfl univ (by let _ := history Y T; exact .univ)
      rw [setIntegral_univ,setIntegral_univ] at ha
      rw [setIntegral_compl (hl _ hd) hg,setIntegral_compl (hl _ hd) hi,ha,ih]
    · intro D hd hm ih
      rw [integral_iUnion (fun i => hl _ (hm i)) hd hg.integrableOn,
        integral_iUnion (fun i => hl _ (hm i)) hd hi.integrableOn]
      exact tsum_congr ih
  exact ((stronglyMeasurable_condExp.mono (history_sub Y T)).aestronglyMeasurable).congr H

def wholeKernel (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℝ → Ω → Coord n)
    (A : ℝ → Ω → State n) (τ : ℕ → ℝ≥0) (d : ℕ) :
    @Kernel Ω (Blocks n d) (allHistory Y) _ :=
  @condDistrib Ω Ω (Blocks n d) _ _ _ m (allHistory Y) (increments A τ d) id P _

instance whole_markov (τ : ℕ → ℝ≥0) (d : ℕ) :
    IsMarkovKernel (wholeKernel P Y A τ d) := by
  unfold wholeKernel
  infer_instance

theorem MeshFormula.whole_fourier (h : MeshFormula B P Y A) (hy : Observed ℱ Y)
    (ha : ∀ t : ℝ≥0, Measurable (A t)) (hτ : Monotone τ)
    (w : Frequencies n d) :
    ∀ᵐ x ∂P, charFun ((wholeKernel P Y A τ d x).map (WithLp.toLp 2)) w =
      jointExp (blockCov B Y τ d x) w := by
  have hc : Continuous (jointPhase w) := by unfold jointPhase; fun_prop
  have hm : Measurable (increments A τ d) :=
    Measurable.of_eval fun i => (ha (τ (i.val+1))).sub (ha (τ i.val))
  have hi : Integrable (fun x => jointPhase w (increments A τ d x)) P :=
    (integrable_const (1:ℝ)).mono' (hc.measurable.comp hm).aestronglyMeasurable
      (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have hid : @Measurable Ω Ω m (allHistory Y) id :=
    fun _ h => all_le hy _ h
  have H := condExp_ae_eq_integral_condDistrib hid hm.aemeasurable hc.stronglyMeasurable hi
  rw [MeasurableSpace.comap_id] at H
  filter_upwards [H.symm.trans (extend_history (T := τ d) hy hi (fun S hs => h hτ hs w))] with x hx
  rw [joint_fourier]
  exact hx

def WholeIncrements (B : Cov n) (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) : Prop :=
  ∀ {τ : ℕ → ℝ≥0} {d : ℕ}, Monotone τ →
    ∀ᵐ x ∂P, Independent (wholeKernel P Y A τ d x) (blockCov B Y τ d x)

theorem MeshFormula.whole (h : MeshFormula B P Y A) (hy : Observed ℱ Y)
    (ha : ∀ t : ℝ≥0, Measurable (A t)) (hs : ∀ i j, B i j = B j i) :
    WholeIncrements B P Y A := by
  intro τ d hτ
  let : ∀ x, IsProbabilityMeasure (wholeKernel P Y A τ d x) :=
    (whole_markov (P := P) (Y := Y) (A := A) τ d).isProbabilityMeasure
  refine simultaneous_joint (K := fun x => wholeKernel P Y A τ d x) ?_ (h.whole_fourier hy ha hτ)
  intro x i j k
  simp only [blockCov,Pi.sub_apply,covariance_symm hs Y _ x j k]


theorem Centered.fourier {μ : Measure (State n)} (h : Centered μ B) (u : State n) :
    charFun μ u = (Real.exp (-(quadratic B u / 2)) : ℂ) := by
  have := h.1
  simp only [id_eq,IsGaussian.charFun_eq',h.2.1,h.2.2,form_apply]
  simp [quadratic,Complex.ofReal_exp]

theorem Independent.fourier {μ : Measure (Blocks n d)} [IsProbabilityMeasure μ]
    {C : Fin d → Cov n} (h : Independent μ C) (w : Frequencies n d) :
    charFun (μ.map (WithLp.toLp 2)) w = jointExp C w := by
  rw [(charFun_eq_pi_iff (E := fun _ : Fin d => State n)).mpr h.1]
  exact Finset.prod_congr rfl fun i _ => (h.2 i).fourier _

theorem ConditionalIncrements.formula (h : ConditionalIncrements B P Y A) (hy : Observed ℱ Y)
    (ha : ∀ t : ℝ≥0, Measurable (A t)) : MeshFormula B P Y A := by
  intro τ d T hτ ht w
  have hc : Continuous (jointPhase w) := by unfold jointPhase; fun_prop
  have hm : Measurable (increments A τ d) :=
    Measurable.of_eval fun i => (ha (τ (i.val+1))).sub (ha (τ i.val))
  have hi : Integrable (fun x => jointPhase w (increments A τ d x)) P :=
    (integrable_const (1:ℝ)).mono' (hc.measurable.comp hm).aestronglyMeasurable
      (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have hid : @Measurable Ω Ω m (history Y T) id :=
    fun _ h => (history_le hy T).trans (ℱ.le T) _ h
  have H := condExp_ae_eq_integral_condDistrib hid hm.aemeasurable hc.stronglyMeasurable hi
  rw [MeasurableSpace.comap_id] at H
  refine H.trans ?_
  filter_upwards [h hτ ht] with x hx
  have : IsProbabilityMeasure (meshKernel P Y A τ d T x) :=
    (mesh_markov (P := P) (Y := Y) (A := A) τ d T).isProbabilityMeasure x
  exact (joint_fourier _ w).symm.trans (hx.fourier w)

theorem ConditionalIncrements.whole (h : ConditionalIncrements B P Y A) (hy : Observed ℱ Y)
    (ha : ∀ t : ℝ≥0, Measurable (A t)) (hs : ∀ i j, B i j = B j i) :
    WholeIncrements B P Y A :=
  MeshFormula.whole (h.formula hy ha) hy ha hs

end FlagAreas.Gaussian
