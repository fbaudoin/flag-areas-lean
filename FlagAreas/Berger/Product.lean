module

public import FlagAreas.Berger.Gaussian
public import FlagAreas.Berger.Average

/-! Rotations on an independent product space and their past events. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}


open ProbabilityTheory

variable {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}
    {ℱ : Filtration ℝ≥0 m} {Z : ℝ → Ω → Row n}
    {s t b c d : ℝ} {A : Set (Ω × Γ)}

def joint (ℱ : Filtration ℝ≥0 m) (hm : ∀ t, Measurable (B t)) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω × Γ)) where
  seq t := (ℱ t).prod (past B t)
  mono' := fun _ _ h => MeasurableSpace.prod_mono (ℱ.mono h) (past_mono _ h)
  le' t := MeasurableSpace.prod_mono (ℱ.le t) (past_le hm t)

def rotate (Z : ℝ → Ω → Row n) (B : ℝ≥0 → Γ → ℝ) (c t : ℝ) (z : Ω × Γ) :=
  wave c (B t.toNNReal z.2) • Z t z.1

theorem rotate_test (L : Form n) (p q : ℕ) (x : ℝ) (z : Row n) :
    test L p q (wave c x • z) = test L p q z * wave ((p-q : ℝ)*c) x := by
  have H : wave c x ^ p * conj (wave c x) ^ q = wave ((p-q : ℝ)*c) x := by
    unfold wave
    rw [← Complex.exp_conj,← Complex.exp_natCast_mul,← Complex.exp_natCast_mul,← Complex.exp_add]
    congr 1
    simp only [map_mul,conj_ofReal,conj_I]
    push_cast
    ring
  rw [← H]
  simp only [test,map_smul,smul_eq_mul,map_mul,mul_pow]
  ring

theorem rotate_obs (p : MomentProblem b P ℱ Z) (hm : ∀ t, Measurable (B t)) (ht : 0 ≤ t) :
    Measurable[joint ℱ hm t.toNNReal] (rotate Z B c t) := by
  have h := p.observed t ht
  have g := past_obs B t.toNNReal
  let _ := ℱ t.toNNReal
  let _ := past B t.toNNReal
  exact ((wave_cont c).measurable.comp (g.comp measurable_snd)).smul (h.comp measurable_fst)

theorem left_event {hm : ∀ t, Measurable (B t)} {r : ℝ≥0}
    (ha : MeasurableSet[joint ℱ hm r] A) (y : Γ) :
    MeasurableSet[ℱ r] {x | (x,y) ∈ A} := by
  let _ := ℱ r
  let _ := past B r
  exact (measurable_id.prodMk measurable_const) ha

theorem right_event {hm : ∀ t, Measurable (B t)} {r : ℝ≥0}
    (ha : MeasurableSet[joint ℱ hm r] A) (x : Ω) :
    MeasurableSet[past B r] {y | (x,y) ∈ A} := by
  let _ := ℱ r
  let _ := past B r
  exact (measurable_const.prodMk measurable_id) ha

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem rotate_sphere (p : MomentProblem b P ℱ Z) (B : ℝ≥0 → Γ → ℝ) (ht : 0 ≤ t) :
    ∀ᵐ z ∂P.prod Q, OnSphere (rotate Z B c t z) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (p.sphere t ht)] with z hz
  simpa [OnSphere,rotate,norm_mul] using hz

theorem moment_meas (p : MomentProblem b P ℱ Z) (ha : MeasurableSet A)
    (L : Form n) (i j : ℕ) (ht : 0 ≤ t) :
    Measurable (fun y => moment P Z {x | (x,y) ∈ A} L i j t) := by
  have H := (((test_smooth L i j).continuous.measurable.comp
    ((p.meas ht).comp measurable_fst)).indicator ha).stronglyMeasurable.integral_prod_left' (μ := P)
  convert H.measurable using 1
  funext y
  unfold moment
  rw [← integral_indicator (show MeasurableSet {x | (x,y) ∈ A} from (measurable_id.prodMk measurable_const) ha)]
  rfl

theorem moment_bound (p : MomentProblem b P ℱ Z) (L : Form n) (i j : ℕ) :
    ∃ C : ℝ, ∀ (E : Set Ω) t, 0 ≤ t → ‖moment P Z E L i j t‖ ≤ C := by
  obtain ⟨C,hC⟩ := sphere_compact.exists_bound_of_continuousOn
    (test_smooth L i j).continuous.continuousOn
  refine ⟨max C 0,fun E t ht => ?_⟩
  apply (norm_setIntegral_le_of_norm_le_const_ae (C := max C 0) (measure_lt_top P E)
    (ae_restrict_of_ae ((p.sphere t ht).mono fun x hx =>
      (hC (Z t x) hx).trans (le_max_left _ _)))).trans
  exact mul_le_of_le_one_right (le_max_right _ _) (by simp)

theorem product_wave (h : IsPreBrownianReal B Q) (hm : ∀ t, Measurable (B t))
    (hs : 0 ≤ s) (ht : s ≤ t) (ha : MeasurableSet[joint ℱ hm s.toNNReal] A)
    {f : Ω → ℂ} (hi : Integrable f P) (u : ℝ) :
    (∫ z in A, f z.1 * wave u (B t.toNNReal z.2) ∂P.prod Q) =
    ∫ y, (∫ x in {x | (x,y) ∈ A}, f x ∂P) *
      (wave u (B s.toNNReal y) * damp s u t) ∂Q := by
  have ha' : MeasurableSet A := (joint ℱ hm).le _ _ ha
  have hI (r : ℝ≥0) : Integrable (fun z : Ω × Γ => f z.1 * wave u (B r z.2)) (P.prod Q) :=
    hi.mul_prod ((integrable_const (1:ℝ)).mono'
      ((wave_cont u).measurable.comp (hm r)).aestronglyMeasurable
      (Eventually.of_forall fun _ => (wave_norm _ _).le))
  have H (r : ℝ≥0) : (∫ z in A, f z.1 * wave u (B r z.2) ∂P.prod Q) =
      ∫ x, f x * (∫ y in {y | (x,y) ∈ A}, wave u (B r y) ∂Q) ∂P := by
    rw [← integral_indicator ha',integral_prod _ ((hI r).indicator ha')]
    apply integral_congr_ae
    filter_upwards with x
    rw [← integral_const_mul, ← integral_indicator
      (show MeasurableSet {y | (x,y) ∈ A} from (measurable_const.prodMk measurable_id) ha')]
    rfl
  have E (x : Ω) := conditional_wave h hm _ _ (Real.toNNReal_mono ht) u (right_event ha x)
  rw [Real.coe_toNNReal _ hs,Real.coe_toNNReal _ (hs.trans ht)] at E
  rw [H]
  simp_rw [E,mul_comm (damp s u t),← mul_assoc]
  rw [integral_mul_const,← H,← integral_indicator ha',
    integral_prod_symm _ ((hI _).indicator ha'),← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  apply congrArg (· * damp s u t)
  rw [← integral_mul_const,← integral_indicator
    (show MeasurableSet {x | (x,y) ∈ A} from (measurable_id.prodMk measurable_const) ha')]
  rfl

end FlagAreas.Berger
