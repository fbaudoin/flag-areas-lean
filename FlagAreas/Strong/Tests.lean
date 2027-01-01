module

public import FlagAreas.Strong.Future

/-! Measurable compensation on stopped inputs. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Strong

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {B : Noise n Ω}
    {s t : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P]
    {c : Rates n}

open ProbabilityTheory

variable {a d R T : ℝ} {V : ℝ → Ω → Frame n}

open scoped FlagAreas.Normal

variable {Γ : Type*} [m' : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 m'} {Y : Noise n Γ} {W : Γ → Frame n}
    {f : ℝ → Input n → Frame n}


open Construction.Dyadic (sample_bounds)

variable {T : ℝ≥0} {A : Set Ω} {D : Set Γ}


open Construction (Fair)
open Construction.Dyadic (idx)

theorem run_joint (hf : ∀ s, Measurable (f s)) : Measurable (Function.uncurry (run f)) := by
  have hc : CompactSpace (Frame n) := inferInstance
  have P (E : Type) [MetricSpace E] [CompactSpace E] : PolishSpace E := inferInstance
  have := @P (Frame n) inferInstance hc
  have : TopologicalSpace.IsCompletelyMetrizableSpace (Frame n) := this.toIsCompletelyMetrizableSpace
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro k
  let g (z : ℕ × Input n) := raw f (Construction.Dyadic.point k z.1) z.2
  have H : Measurable g := measurable_from_prod_countable_right fun i =>
    (hf (Construction.Dyadic.point k i)).comp (cut_meas (Construction.Dyadic.point k i).toNNReal)
  have hm : Measurable (fun z : ℝ × Input n => idx k (max z.1 0)) := by
    unfold idx
    apply (show Monotone (Nat.floor : ℝ → ℕ) from Nat.floor_mono).measurable.comp
    fun_prop
  exact (H.comp (hm.prodMk measurable_snd)).stronglyMeasurable

def test (f : ℝ → Input n → Frame n) (F G : Frame n → ℂ) : ℝ → Input n → ℂ :=
  compensated (fun t z => F (run f t z)) (fun t z => G (run f t z))

variable {F G : Frame n → ℂ}

theorem test_meas (hf : ∀ s, Measurable (f s)) (hF : Continuous F) (hG : Continuous G)
    (ht : 0 ≤ t) : Measurable (test f F G t) := by
  have H0 : Measurable (fun z : ℝ × Input n => (max z.1 0,z.2)) :=
    (measurable_fst.max measurable_const).prodMk measurable_snd
  have H := hG.measurable.comp ((run_joint hf).comp H0)
  dsimp only [Function.comp_def, Function.uncurry] at H
  unfold test compensated accumulated
  simp only [intervalIntegral.integral_of_le ht]
  exact (hF.measurable.comp (run_meas hf t)).sub
    (H.stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Ioc 0 t))).measurable

theorem test_cut (f : ℝ → Input n → Frame n) (F G : Frame n → ℂ)
    (T : ℝ≥0) (z : Input n) : test f F G T (cut T z) = test f F G T z := by
  have H (s : ℝ) (hs : s ∈ Icc 0 (T:ℝ)) : run f s (cut T z) = run f s z := by
    rw [← run_cut f hs.1,cut_cut (Real.toNNReal_le_iff_le_coe.mpr hs.2),run_cut f hs.1]
  unfold test compensated accumulated
  simp only [intervalIntegral.integral_of_le T.coe_nonneg,H _ ⟨T.coe_nonneg,le_rfl⟩]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  dsimp only
  rw [max_eq_left hs.1.le,H _ ⟨hs.1.le,hs.2⟩]

omit [IsProbabilityMeasure Q] in
theorem test_adapted (hf : ∀ s, Measurable (f s)) (hF : Continuous F) (hG : Continuous G)
    (hw : Measurable[𝒢 0] W) (y : Brownian Q 𝒢 Y c) (T : ℝ≥0) :
    StronglyMeasurable[𝒢 T] (test f F G T ∘ input W Y) := by
  have H := (test_meas hf hF hG T.coe_nonneg).comp (cut_input hw y T)
  simp only [Function.comp_def,test_cut] at H
  exact H.stronglyMeasurable

omit [IsProbabilityMeasure P] in
theorem test_eq (p : ContinuousFrame P ℱ U) (e : Reads P U B f) (F G : Frame n → ℂ) :
    ∀ᵐ x ∂P, ∀ t : ℝ≥0, test f F G t (input (U 0) B x) =
      compensated (fun s z => F (U s z)) (fun s z => G (U s z)) t x := by
  filter_upwards [e.eq p] with x hx t
  unfold test compensated accumulated
  simp_rw [hx _ t.coe_nonneg,hx _ (le_max_right _ _)]
  rfl


variable {D' : Directions n} {φ : Mat n → ℂ}

theorem source (p : ContinuousFrame P ℱ U) (b : Brownian P ℱ B c)
    (hf : ∀ s, Measurable (f s)) (e : Reads P U B f)
    (hp : MatrixProblem D' P ℱ U) (hφ : ContDiff ℝ 2 φ) :
    Fair P ℱ (fun t => test f (fun W => φ W) (matrixOperator D' φ) t ∘ input (U 0) B) := by
  have E := test_eq p e (fun W => φ W) (matrixOperator D' φ)
  have L := hp φ hφ
  have H := p.bounded D' hφ
  refine ⟨test_adapted hf (hφ.continuous.comp continuous_subtypeVal)
    (matrixOperator_continuous D' hφ) (start_meas p) b,?_,?_⟩
  · intro t
    exact (L.mean H t).1.congr (E.mono fun _ hx => (hx t).symm)
  intro s t hst A ha
  have K (r : ℝ≥0) : (∫ x in A,
      (test f (fun W => φ W) (matrixOperator D' φ) r ∘ input (U 0) B) x ∂P) =
      ∫ x in A, compensated (fun t z => φ (U t z)) (fun t z => matrixOperator D' φ (U t z)) r x ∂P :=
    integral_congr_ae (ae_restrict_of_ae (E.mono fun _ hx => hx r))
  rw [K,K]
  exact (Uniqueness.event_mean L H (s := (s:ℝ)) s.val_nonneg
    (by rw [Real.toNNReal_coe];exact ha) (show (s:ℝ) ≤ t from hst)).symm

theorem transfer_problem (p : ContinuousFrame P ℱ U) (b : Brownian P ℱ B c)
    (hf : ∀ s, Measurable (f s)) (e : Reads P U B f)
    (hw : Measurable[𝒢 0] W) (y : Brownian Q 𝒢 Y c) (h : Matching P U B Q W Y)
    (hp : MatrixProblem D' P ℱ U) : MatrixProblem D' Q 𝒢 (motion f W Y) := by
  intro φ hφ
  let K := test f (fun W => φ W) (matrixOperator D' φ)
  have H := source p b hf e hp hφ
  have hF : Continuous (fun V : Frame n => φ V) := hφ.continuous.comp continuous_subtypeVal
  have hG := matrixOperator_continuous D' hφ
  have hm (r : ℝ≥0) : Measurable (K r) := test_meas hf hF hG r.coe_nonneg
  have hu := input_meas (start_meas p) b
  have hy := input_meas hw y
  apply Fair.localTest
  change Fair Q 𝒢 (fun t => K t ∘ input W Y)
  refine ⟨test_adapted hf hF hG hw y,?_,?_⟩
  · intro t
    rw [← integrable_map_measure (hm t).aestronglyMeasurable hy.aemeasurable,
      show Q.map _ = P.map _ from h,
      integrable_map_measure (hm t).aestronglyMeasurable hu.aemeasurable]
    exact H.int t
  intro s t hst A ha
  obtain ⟨v,hv,hb,he⟩ := match_event p b hw y h ha
  have J (r : ℝ≥0) : (∫ x in A, (K r ∘ input W Y) x ∂Q) =
      ∫ z, (K r ∘ input (U 0) B) z ∂P.withDensity v := by
    simp only [Function.comp_apply]
    rw [← integral_map hy.aemeasurable (hm r).aestronglyMeasurable,he,
      integral_map hu.aemeasurable (hm r).aestronglyMeasurable]
  rw [J,J]
  exact Immersion.martingale_mean hv hb H.martingale hst

end FlagAreas.Strong
