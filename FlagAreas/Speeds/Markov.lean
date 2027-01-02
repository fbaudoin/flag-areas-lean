module

public import FlagAreas.Speeds.Sphere
public import FlagAreas.Normal.Strong
public import FlagAreas.Manuscript.Flow

/-! The strong Markov property of a matrix martingale problem and of each row. -/

open FlagAreas.Construction FlagAreas.SkewProduct ProbabilityTheory
open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open FlagAreas.Normal (Known grid_limit tick_nonneg)
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Speeds

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 m} {𝒢 : Filtration ℝ≥0 k} {D : Directions n}
    {U : ℝ → Ω → Frame n} {T : ℝ → Γ → Frame n} {A : Set Ω} {g : Frame n → ℂ}

/-- The transition operator read from a solution T started at the identity. -/
def heatOn (Q : Measure Γ) (T : ℝ → Γ → Frame n) (t : ℝ) (g : Frame n → ℂ) (V : Frame n) : ℂ :=
  ∫ y, g (V * T t y) ∂Q

theorem heatOn_cont (q : ContinuousFrame Q 𝒢 T) {t : ℝ} (ht : 0 ≤ t) (hg : Continuous g) :
    Continuous (heatOn Q T t g) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hfc (E : Type) [MetricSpace E] : FirstCountableTopology E := inferInstance
  have : FirstCountableTopology (Frame n) := hfc (Frame n)
  refine continuous_of_dominated (bound := fun _ => C) (fun V => ?_)
    (fun V => .of_forall fun y => hC _ trivial) (integrable_const _)
    (.of_forall fun y => hg.comp (continuous_id.mul continuous_const))
  exact (hg.measurable.comp (Normal.observed (Mixture.shifted_cont V q) ht)).aestronglyMeasurable

def frozen (ℱ : Filtration ℝ≥0 m) (s : ℝ≥0) : Filtration ℝ≥0 m where
  seq _ := ℱ s
  mono' := monotone_const
  le' _ := ℱ.le s

/-- Continue from the frame at time s with independent increments. -/
def continued (U : ℝ → Ω → Frame n) (s : ℝ≥0) (T : ℝ → Γ → Frame n) (t : ℝ) (z : Ω × Γ) :
    Frame n := U s z.1 * T t z.2

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem continued_cont (p : ContinuousFrame P ℱ U) (s : ℝ≥0) (q : ContinuousFrame Q 𝒢 T) :
    ContinuousFrame (P.prod Q) (together (frozen ℱ s) 𝒢) (continued U s T) := by
  have H {Ω' Γ' : Type _} [MeasurableSpace Ω'] [MeasurableSpace Γ'] {X : Ω' → Frame n}
      {Y : Γ' → Frame n} (hX : ∀ i j, Measurable fun x => X x i j)
      (hY : ∀ i j, Measurable fun y => Y y i j) (i j : Fin n) :
      Measurable fun z : Ω' × Γ' => (X z.1 * Y z.2 : Frame n) i j := by
    change Measurable fun z : Ω' × Γ' => ((X z.1 : Mat n) * (Y z.2 : Mat n)) i j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun l _ =>
      ((hX i l).comp measurable_fst).mul ((hY l j).comp measurable_snd)
  refine ⟨fun t => @H Ω Γ (ℱ s) (𝒢 t) (U s) (T t) (p.entry s) (q.entry t),
    fun t ht => H (X := U s) (Y := T t) (fun i j => (p.entry s i j).mono (ℱ.le _) le_rfl)
      (q.negative t ht),?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae q.paths] with z hz
  exact continuousOn_const.mul hz

theorem continued_problem (p : ContinuousFrame P ℱ U) (s : ℝ≥0) (q : ContinuousFrame Q 𝒢 T)
    (hq : MatrixProblem D Q 𝒢 T) (hc : ∀ y, ContinuousOn (fun t => T t y) (Ici 0)) :
    MatrixProblem D (P.prod Q) (together (frozen ℱ s) 𝒢) (continued U s T) := by
  intro F hf
  let f (V : Frame n) := F V
  let g := matrixOperator D F
  have cf : Continuous f := hf.continuous.comp continuous_subtypeVal
  have cg : Continuous g := matrixOperator_continuous D hf
  have c := continued_cont p s q
  have int {h : Frame n → ℂ} (hh : Continuous h) {t : ℝ} (ht : 0 ≤ t) :
      Integrable (fun z => h (continued U s T t z)) (P.prod Q) := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
    exact (integrable_const C).mono' (hh.measurable.comp (Normal.observed c ht)).aestronglyMeasurable
      (.of_forall fun _ => hC _ trivial)
  apply Fair.localTest
  refine SkewProduct.fair (frame_regular c) (fun z => continuousOn_const.mul (hc z.2)) cf cg ?_
  intro a A ha t ht
  apply other_deriv (f := fun a z => f (continued U s T a z))
    (g := fun a z => g (continued U s T a z))
    ((together (frozen ℱ s) 𝒢).le _ _ ha) ht
    (fun a ha => int cf (NNReal.coe_nonneg _ |>.trans ha.le))
    (fun a ha => int cg (NNReal.coe_nonneg _ |>.trans ha.le))
  · obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cg.continuousOn
    exact ⟨C,fun _ _ _ => hC _ trivial⟩
  intro x b hb
  have he : MeasurableSet[𝒢 (a:ℝ).toNNReal] {y | (x,y) ∈ A} := by
    rw [Real.toNNReal_coe]
    let _ := ℱ s
    let _ := 𝒢 a
    exact measurable_prodMk_left ha
  exact Uniqueness.event_deriv (Mixture.shifted_problem (U s x) hq F hf)
    ((Mixture.shifted_cont (U s x) q).bounded D hf) a.coe_nonneg he hb

/-- The process after time s, seen from its own later filtration. -/
theorem later_problem (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U) (s : ℝ≥0) :
    ContinuousFrame P (Normal.later ℱ s) (fun t => U (s+t)) ∧
      MatrixProblem D P (Normal.later ℱ s) (fun t => U (s+t)) := by
  have hU (t : ℝ) (i j : Fin n) : Measurable fun ω => U t ω i j := by
    rcases lt_or_ge t 0 with ht | ht
    · exact p.negative t ht i j
    · exact (p.entry ⟨t,ht⟩ i j).mono (ℱ.le _) le_rfl
  refine ⟨⟨fun t i j => ?_,fun t _ i j => hU _ i j,?_⟩,fun F hF => ?_⟩
  · change Measurable[ℱ (s+t)] (fun ω => U ((s:ℝ)+t) ω i j)
    rw [← NNReal.coe_add]
    exact p.entry (s+t) i j
  · filter_upwards [p.paths] with ω hω
    exact hω.comp (f := fun t : ℝ => s+t) (by fun_prop) fun _ ht => add_nonneg s.coe_nonneg ht
  have cf : Continuous (fun V : Frame n => F V) := hF.continuous.comp continuous_subtypeVal
  have cg := matrixOperator_continuous D hF
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  have hm : Measurable[ℱ s] (fun ω => F (U s ω)) := (frame_regular p).seen _ cf s
  exact Normal.restart s (hp F hF) hm.stronglyMeasurable
    ((integrable_const C).mono' (hm.mono (ℱ.le _) le_rfl).aestronglyMeasurable
      (.of_forall fun _ => hC _ trivial))
    (p.paths.mono fun _ hx => cg.comp_continuousOn hx)

/-- The Markov property at a deterministic time, for continuous functions of the frame. -/
theorem frame_markov [NeZero n] (hD : ∀ i j, Skew (D i j))
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (q : ContinuousFrame Q 𝒢 T) (hq : MatrixProblem D Q 𝒢 T) (h0 : ∀ᵐ y ∂Q, T 0 y = 1)
    (hc : ∀ y, ContinuousOn (fun t => T t y) (Ici 0))
    (s : ℝ≥0) (hA : MeasurableSet[ℱ s] A) {t : ℝ} (ht : 0 ≤ t) (hg : Continuous g) :
    (∫ ω in A, g (U (s+t) ω) ∂P) = ∫ ω in A, heatOn Q T t g (U s ω) ∂P := by
  have c := continued_cont p s q
  have d := continued_problem p s q hq hc
  obtain ⟨a,b⟩ := later_problem p hp s
  have hA' : MeasurableSet A := ℱ.le _ _ hA
  have start : Uniqueness.Agree P (fun t => U (s+t)) A (P.prod Q) (continued U s T)
      (A ×ˢ univ) 0 := by
    intro F hF
    have e : (fun z => F (continued U s T 0 z)) =ᵐ[P.prod Q] fun z => F (U s z.1) := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae h0] with z hz
      simp [continued,hz]
    rw [integral_congr_ae (ae_restrict_of_ae e),← Measure.prod_restrict,Measure.restrict_univ,
      integral_fun_fst (fun ω => F (U s ω))]
    simp
  have E := start.propagate hD a b c d le_rfl ht
    (by
      rw [Real.toNNReal_zero]
      change MeasurableSet[ℱ (s+0)] A
      rwa [add_zero])
    (by
      change MeasurableSet[(ℱ s).prod (𝒢 _)] (A ×ˢ univ)
      exact @MeasurableSet.prod _ _ (ℱ s) (𝒢 _) _ _ hA MeasurableSet.univ)
  have M := E.map (Uniqueness.read_meas a ht) (Uniqueness.read_meas c ht)
  let φ : Uniqueness.Entries n → ℂ := Function.extend (Symmetry.entries (n := n)) g (fun _ => 0)
  have hφ : Measurable φ :=
    (Normal.entry_embedding n).measurable_extend hg.measurable measurable_const
  have eφ (V : Frame n) : φ (Symmetry.entries V) = g V :=
    (Normal.entry_embedding n).injective.extend_apply g _ V
  have K := congrArg (fun μ => ∫ z, φ z ∂μ) M
  rw [integral_map (Uniqueness.read_meas a ht).aemeasurable hφ.aestronglyMeasurable,
    integral_map (Uniqueness.read_meas c ht).aemeasurable hφ.aestronglyMeasurable] at K
  have h₁ (ω : Ω) : φ (Uniqueness.readFrame (fun t => U (s+t)) t ω) = g (U (s+t) ω) := eφ _
  have h₂ (z : Ω × Γ) : φ (Uniqueness.readFrame (continued U s T) t z) =
      g (continued U s T t z) := eφ _
  simp only [h₁,h₂] at K
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hi : Integrable (fun z => g (continued U s T t z)) (P.prod Q) :=
    (integrable_const C).mono' (hg.measurable.comp (Normal.observed c ht)).aestronglyMeasurable
      (.of_forall fun _ => hC _ trivial)
  rw [K,setIntegral_prod _ hi.integrableOn]
  simp only [Measure.restrict_univ]
  rfl

variable {τ : Ω → ℝ≥0}

/-- The Markov property at every finite stopping time. -/
theorem frame_strong [NeZero n] (hD : ∀ i j, Skew (D i j))
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (q : ContinuousFrame Q 𝒢 T) (hq : MatrixProblem D Q 𝒢 T) (h0 : ∀ᵐ y ∂Q, T 0 y = 1)
    (hc : ∀ y, ContinuousOn (fun t => T t y) (Ici 0))
    (hτ : Known ℱ τ univ) (ha : Known ℱ τ A) {t : ℝ} (ht : 0 ≤ t) (hg : Continuous g) :
    (∫ ω in A, g (U (τ ω+t) ω) ∂P) = ∫ ω in A, heatOn Q T t g (U (τ ω) ω) ∂P := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hh := heatOn_cont q ht hg
  obtain ⟨C',hC'⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  have H := grid_limit hτ ha (P := P) (f := fun s x => g (U (s+t) x))
    (fun s hs => hg.measurable.comp (Normal.observed p (add_nonneg hs ht)))
    (fun _ _ _ => hC _ trivial)
    (p.paths.mono fun _ hx => hg.comp_continuousOn
      (hx.comp (f := fun s => s+t) (by fun_prop) fun _ hs => add_nonneg hs ht))
  have K := grid_limit hτ ha (P := P) (f := fun s x => heatOn Q T t g (U s x))
    (fun s hs => hh.measurable.comp (Normal.observed p hs))
    (fun _ _ _ => hC' _ trivial) (p.paths.mono fun _ hx => hh.comp_continuousOn hx)
  apply tendsto_nhds_unique H
  refine K.congr (fun k => tsum_congr fun j => ?_)
  let a : ℝ≥0 := ⟨Normal.tick k j,tick_nonneg k j⟩
  have h : MeasurableSet[ℱ a] (Normal.sliceAt τ A k j) := by
    have H' := ha.slice k j
    rwa [Real.toNNReal_of_nonneg (tick_nonneg k j)] at H'
  exact (frame_markov hD p hp q hq h0 hc a h ht hg).symm

/-- One row after multiplication by the increment. -/
def moveRow (T : ℝ → Γ → Frame n) (t : ℝ) (w : Row n × Γ) : Row n :=
  fun j => ∑ l, w.1 l * T t w.2 l j

omit [IsProbabilityMeasure Q] in
theorem moveRow_meas (q : ContinuousFrame Q 𝒢 T) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (moveRow T t) := by
  have hT (i j : Fin n) : Measurable fun y => T t y i j := by
    have h := q.entry ⟨t,ht⟩ i j
    exact h.mono (𝒢.le _) le_rfl
  exact Measurable.of_eval fun j => Finset.measurable_fun_sum _ fun l _ =>
    ((measurable_pi_apply l).comp measurable_fst).mul ((hT l j).comp measurable_snd)

/-- Each row is a strong Markov process with its own transition kernels. -/
theorem row_transition [NeZero n] (hD : ∀ i j, Skew (D i j))
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U) (r : Fin n) :
    ∃ K : ℝ≥0 → Kernel (Row n) (Row n), (∀ t, IsMarkovKernel (K t)) ∧
      Manuscript.StrongTransition P ℱ (rowPath U r) K := by
  obtain ⟨R,T,q,h0,hq,hc⟩ := matrix_solution_continuous (1 : Frame n) hD
  let L := Kernel.const (Row n) (R : Measure (Sample n))
  refine ⟨fun t => Manuscript.update L (moveRow T t) (moveRow_meas q t.coe_nonneg),
    fun _ => inferInstance,?_⟩
  intro τ A hτ ha t
  have hr : Continuous (fun V : Frame n => V r) :=
    (row_smooth r).continuous.comp continuous_subtypeVal
  have meas {s : ℝ} (hs : 0 ≤ s) : AEMeasurable (fun ω => rowPath U r (τ ω+s) ω) P :=
    Strong.random_meas (X := fun u ω => rowPath U r (u+s) ω) hτ
      (fun u hu => hr.measurable.comp (Normal.observed p (add_nonneg hu hs)))
      (p.paths.mono fun _ hx => hr.comp_continuousOn
        (hx.comp (f := fun u => u+s) (by fun_prop) fun _ hu => add_nonneg hu hs))
  have hm : AEMeasurable (fun ω => rowPath U r (τ ω) ω) P := by
    simpa only [add_zero] using meas le_rfl
  have ht := meas t.coe_nonneg
  have mv := moveRow_meas q t.coe_nonneg
  rw [← Manuscript.map_compProd _ _ _ mv,Measure.compProd_const]
  apply Measure.ext_of_charFunDual
  funext l
  let f (z : Row n) := Complex.exp ((l z : ℂ) * Complex.I)
  have hf : Continuous f := by unfold f; fun_prop
  have hi : Integrable (fun w : Row n × Sample n => f (moveRow T t w))
      (((P.restrict A).map (fun ω => rowPath U r (τ ω) ω)).prod (R : Measure (Sample n))) :=
    (integrable_const (1 : ℝ)).mono' (hf.measurable.comp mv).aestronglyMeasurable
      (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have S := frame_strong hD p hp q hq h0 hc hτ ha t.coe_nonneg (hf.comp hr)
  erw [charFunDual_apply,charFunDual_apply,integral_map ht.restrict hf.aestronglyMeasurable,
    integral_map mv.aemeasurable hf.aestronglyMeasurable]
  refine S.trans (Eq.trans ?_ (integral_prod _ hi).symm)
  rw [integral_map hm.restrict hi.aestronglyMeasurable.integral_prod_right']
  rfl

end FlagAreas.Speeds
