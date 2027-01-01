module

public import FlagAreas.Strong.Increments
public import FlagAreas.Normal.Grid
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Passing a stationary conditional law through grid approximations of a finite stopping time. -/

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

variable {Z : Ω → Frame n} {D : Directions n}

open FlagAreas.Normal
open scoped BoundedContinuousFunction

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [BorelSpace E]
    {τ : Ω → ℝ≥0} {A : Set Ω} {X : ℝ → Ω → E}

omit [IsProbabilityMeasure P] in
theorem random_meas (h : Known ℱ τ univ) (hm : ∀ s, 0 ≤ s → Measurable (X s))
    (hc : ∀ᵐ x ∂P, ContinuousOn (fun s => X s x) (Ici 0)) :
    AEMeasurable (fun x => X (τ x) x) P := by
  apply aemeasurable_of_tendsto_metrizable_ae' (f := fun k x => X (rounded τ k x) x)
    (fun k => (rounded_meas h hm k).aemeasurable)
  filter_upwards [hc] with x hx
  exact (hx (τ x) (τ x).coe_nonneg).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tick_limit _,.of_forall fun _ => tick_nonneg _ _⟩)

theorem stopped_law (h : Known ℱ τ univ) (ha : Known ℱ τ A)
    (hm : ∀ s, 0 ≤ s → Measurable (X s))
    (hc : ∀ᵐ x ∂P, ContinuousOn (fun s => X s x) (Ici 0))
    (hl : ∀ s : ℝ≥0, ∀ D, MeasurableSet[ℱ s] D →
      (P.restrict D).map (X s) = P D • P.map (X 0)) :
    (P.restrict A).map (fun x => X (τ x) x) = P A • P.map (X 0) := by
  have : IsFiniteMeasure (P A • P.map (X 0)) := ⟨by
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g (x : E) := (f x : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp f.continuous
  let m₀ := ∫ x, g (X 0 x) ∂P
  have H := grid_limit h ha (P := P) (f := fun s x => g (X s x))
    (fun s hs => hg.measurable.comp (hm _ hs)) (C := ‖f‖)
    (fun _ _ _ => by rw [show ∀ x, ‖g x‖ = ‖f x‖ from fun _ => Complex.norm_real _]; exact f.norm_coe_le_norm _)
    (hc.mono fun _ hx => hg.comp_continuousOn hx)
  have K := grid_limit h ha (P := P) (f := fun _ _ => m₀)
    (fun _ _ => measurable_const) (C := ‖m₀‖) (fun _ _ _ => le_rfl)
    (ae_of_all _ fun _ => continuousOn_const)
  have J : (∫ x in A, g (X (τ x) x) ∂P) = ∫ _ in A, m₀ ∂P := by
    apply tendsto_nhds_unique H
    refine K.congr fun k => tsum_congr fun j => ?_
    have hj := ha.slice k j
    have L := hl (tick k j).toNNReal (sliceAt τ A k j) hj
    rw [Real.coe_toNNReal _ (tick_nonneg k j)] at L
    rw [← integral_map (hm _ (tick_nonneg k j)).aemeasurable hg.measurable.aestronglyMeasurable,
      L,integral_smul_measure,integral_map (hm _ le_rfl).aemeasurable hg.measurable.aestronglyMeasurable,
      setIntegral_const]
    rfl
  rw [integral_map (random_meas h hm hc).restrict f.continuous.measurable.aestronglyMeasurable,
    integral_smul_measure,integral_map (hm _ le_rfl).aemeasurable f.continuous.measurable.aestronglyMeasurable]
  rw [setIntegral_const] at J
  apply Complex.ofReal_injective
  simpa only [m₀,g,integral_complex_ofReal,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul,
    measureReal_def] using J


open FlagAreas.Construction FlagAreas.Construction.Dyadic

abbrev Samples (n : ℕ) := (ℕ → ℕ → Frame n) × (ℕ → ℕ → Value n)

def extract (p : Trajectory n) : Samples n :=
  (fun k j => p.1 (Dyadic.point k j).toNNReal,fun k j => p.2 (Dyadic.point k j).toNNReal)

def extend (p : Samples n) : Trajectory n :=
  (fun s => limUnder atTop (fun k => p.1 k (idx k s)),
    fun s => limUnder atTop (fun k => p.2 k (idx k s)))

theorem extract_meas (n : ℕ) : Measurable (extract (n := n)) :=
  (Measurable.of_eval fun k => Measurable.of_eval fun j =>
    (measurable_pi_apply (Dyadic.point k j).toNNReal).comp measurable_fst).prodMk
    (Measurable.of_eval fun k => Measurable.of_eval fun j =>
      (measurable_pi_apply (Dyadic.point k j).toNNReal).comp measurable_snd)

theorem extend_meas (n : ℕ) : Measurable (extend (n := n)) := by
  have hc : CompactSpace (Frame n) := inferInstance
  have K (E : Type) [MetricSpace E] [CompactSpace E] : PolishSpace E := inferInstance
  have := @K (Frame n) inferInstance hc
  have : TopologicalSpace.IsCompletelyMetrizableSpace (Frame n) := this.toIsCompletelyMetrizableSpace
  apply Measurable.prodMk
  · exact Measurable.of_eval fun s =>
      (StronglyMeasurable.limUnder (l := atTop) fun k =>
        (show Measurable (fun z : Samples n => z.1 k (idx k s)) by fun_prop).stronglyMeasurable).measurable
  · exact Measurable.of_eval fun s =>
      (StronglyMeasurable.limUnder (l := atTop) fun k =>
        (show Measurable (fun z : Samples n => z.2 k (idx k s)) by fun_prop).stronglyMeasurable).measurable

def shifted (U : ℝ → Ω → Frame n) (B : Noise n Ω) (s : ℝ) :=
  joint (relative U s.toNNReal) (future s.toNNReal B)

omit [IsProbabilityMeasure P] in
theorem shifted_meas (p : ContinuousFrame P ℱ U) (b : Brownian P ℱ B c)
    (s : ℝ) : Measurable (shifted U B s) := by
  let r := s.toNNReal
  exact (Measurable.of_eval fun t : ℝ≥0 => (Normal.observed p r.coe_nonneg).inv.mul
    (Normal.observed p (add_nonneg r.coe_nonneg t.coe_nonneg))).prodMk
    (Measurable.of_eval fun t => read (later b r) t.coe_nonneg)

omit [IsProbabilityMeasure P] in
theorem shifted_cont (p : ContinuousFrame P ℱ U) (b : Brownian P ℱ B c) :
    ∀ᵐ x ∂P, Continuous (fun s => extract (shifted U B s x)) ∧
      ∀ s, extend (extract (shifted U B s x)) = shifted U B s x := by
  filter_upwards [p.paths,b.paths] with x hx hy
  have H (s t : ℝ) : 0 ≤ (s.toNNReal:ℝ) + t.toNNReal :=
    add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  let A (s t : ℝ) := (U s.toNNReal x)⁻¹ * U ((s.toNNReal:ℝ) + t.toNNReal) x
  let C (s t : ℝ) := fun i : Axes n =>
    B i.1 i.2 ((s.toNNReal:ℝ) + t.toNNReal) x - B i.1 i.2 s.toNNReal x
  have hA : Continuous (Function.uncurry A) := by
    exact (hx.comp_continuous (f := fun z : ℝ × ℝ => (z.1.toNNReal:ℝ)) (by fun_prop)
      (fun z => NNReal.coe_nonneg _)).inv.mul
      (hx.comp_continuous (f := fun z : ℝ × ℝ => (z.1.toNNReal:ℝ) + z.2.toNNReal)
        (by fun_prop) fun z => H _ _)
  have hC : Continuous (Function.uncurry C) := by
    refine continuous_pi fun i => ?_
    have h := (hy i.1 i.2).2
    exact (h.comp_continuous (f := fun z : ℝ × ℝ => (z.1.toNNReal:ℝ) + z.2.toNNReal)
      (by fun_prop) (fun z => H _ _)).sub
      (h.comp_continuous (f := fun z : ℝ × ℝ => (z.1.toNNReal:ℝ)) (by fun_prop)
        (fun z => NNReal.coe_nonneg _))
  constructor
  · exact (continuous_pi fun k => continuous_pi fun j => hA.comp
      (continuous_id.prodMk (continuous_const (y := Dyadic.point k j)))).prodMk
      (continuous_pi fun k => continuous_pi fun j => hC.comp
        (continuous_id.prodMk (continuous_const (y := Dyadic.point k j))))
  intro s
  apply Prod.ext
  · funext t
    have e := (hA.tendsto (s,(t:ℝ))).comp (tendsto_const_nhds.prodMk_nhds (sample_limit t.coe_nonneg))
    have L := e.limUnder_eq
    simp only [Function.comp_def,Function.uncurry,A,Real.toNNReal_coe] at L
    exact L
  · funext t
    have e := (hC.tendsto (s,(t:ℝ))).comp (tendsto_const_nhds.prodMk_nhds (sample_limit t.coe_nonneg))
    have L := e.limUnder_eq
    simp only [Function.comp_def,Function.uncurry,C,Real.toNNReal_coe] at L
    exact L


theorem stopping [NeZero n] (p : Solution P ℱ U B c a)
    (hD : ∀ i j, Skew (D i j)) (hd : Diagonal D c) (ha : Correction D a)
    (h : Known ℱ τ univ) (hA : Known ℱ τ A) :
    AEMeasurable (fun x => shifted U B (τ x) x) P ∧
    (P.restrict A).map (fun x => shifted U B (τ x) x) =
      P A • P.map (joint (relative U 0) (future 0 B)) := by
  let X := fun s => extract ∘ shifted U B s
  have hm (s : ℝ) (_ : 0 ≤ s) : Measurable (X s) :=
    (extract_meas n).comp (shifted_meas p.continuous p.drivers s)
  have hc : ∀ᵐ x ∂P, ContinuousOn (fun s => X s x) (Ici 0) :=
    (shifted_cont p.continuous p.drivers).mono fun _ hx => hx.1.continuousOn
  have hl (s : ℝ≥0) (E : Set Ω) (he : MeasurableSet[ℱ s] E) :
      (P.restrict E).map (X s) = P E • P.map (X 0) := by
    unfold X
    rw [← Measure.map_map (extract_meas n) (shifted_meas p.continuous p.drivers s),
      ← Measure.map_map (extract_meas n) (shifted_meas p.continuous p.drivers 0)]
    simp only [shifted,Real.toNNReal_coe,Real.toNNReal_zero]
    rw [increments p hD hd ha s he,Measure.map_smul]
    exact (extract_meas n).aemeasurable
  have K₀ (E : Type) [MetricSpace E] : TopologicalSpace.MetrizableSpace
      ((ℕ → ℕ → E) × (ℕ → ℕ → Value n)) := inferInstance
  have : TopologicalSpace.MetrizableSpace (Samples n) := @K₀ (Frame n) inferInstance
  have H := random_meas h hm hc
  have K : extend ∘ (fun x => X (τ x) x) =ᵐ[P] fun x => shifted U B (τ x) x :=
    (shifted_cont p.continuous p.drivers).mono fun _ hx => hx.2 _
  refine ⟨((extend_meas n).comp_aemeasurable H).congr K,?_⟩
  rw [← Measure.map_congr (ae_restrict_of_ae K),
    ← AEMeasurable.map_map_of_aemeasurable (extend_meas n).aemeasurable H.restrict,
    stopped_law h hA hm hc hl,Measure.map_smul,Measure.map_map (extend_meas n) (hm 0 le_rfl)]
  · have E : extend ∘ X 0 =ᵐ[P] shifted U B 0 :=
      (shifted_cont p.continuous p.drivers).mono fun _ hx => hx.2 _
    rw [Measure.map_congr E,shifted,Real.toNNReal_zero]
  · exact (extend_meas n).aemeasurable

end FlagAreas.Strong
