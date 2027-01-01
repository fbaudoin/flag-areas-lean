module

public import FlagAreas.Patching.After
public import FlagAreas.Construction.Martingale

/-! An adapted version of the accumulated drift, valid on all continuous paths. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Patching

variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t T C : ℝ} {F G Y : ℝ → Ω → ℂ}
    {X : ℝ → Ω → E} {A : Set Ω}

open Construction.Dyadic (sample_bounds)

theorem sample_limit (ht : 0 ≤ t) :
    Tendsto (fun n => Construction.Dyadic.sample n t) atTop (𝓝[Ici 0] t) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (sample_bounds n ht).1.1⟩
  have H := (tendsto_const_nhds (x := t)).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  rw [sub_zero] at H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le H tendsto_const_nhds
    (fun n => sub_le_comm.mp (sample_bounds n ht).2) (fun n => (sample_bounds n ht).1.2)

def approximate (G : ℝ → Ω → ℂ) (t : ℝ) (n : ℕ) (z : ℝ × Ω) :=
  G (min t (Construction.Dyadic.sample n z.1)) z.2

def observedDrift (G : ℝ → Ω → ℂ) (t : ℝ) (z : ℝ × Ω) : ℂ :=
  ↑(limsup (fun n => (approximate G t n z).re) atTop) +
  ↑(limsup (fun n => (approximate G t n z).im) atTop) * Complex.I

theorem drift_meas (ht : 0 ≤ t) (h : ∀ u ∈ Icc 0 t, Measurable (G u)) :
    Measurable (observedDrift G t) := by
  have H (n : ℕ) : Measurable (approximate G t n) := by
    let f (z : ℕ × Ω) := G (min t (Construction.Dyadic.point n z.1)) z.2
    have hf : Measurable f := measurable_from_prod_countable_right fun k =>
      h (min t (Construction.Dyadic.point n k)) ⟨le_min ht (by unfold Construction.Dyadic.point; positivity),min_le_left _ _⟩
    have hi : Measurable (Construction.Dyadic.idx n) := by
      apply Monotone.measurable
      intro x y h
      exact Nat.floor_mono (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^n))
    exact hf.comp ((hi.comp measurable_fst).prodMk measurable_snd)
  have hr : Measurable (fun z => limsup (fun n => (approximate G t n z).re) atTop) := Measurable.limsup (f := fun n z => (approximate G t n z).re)
    (fun n => Complex.measurable_re.comp (H n))
  have hi : Measurable (fun z => limsup (fun n => (approximate G t n z).im) atTop) := Measurable.limsup (f := fun n z => (approximate G t n z).im)
    (fun n => Complex.measurable_im.comp (H n))
  exact (Complex.measurable_ofReal.comp hr).add
    ((Complex.measurable_ofReal.comp hi).mul measurable_const)

omit m in
theorem drift_eq {x : Ω} (h : ContinuousOn (fun s => G s x) (Ici 0))
    {u : ℝ} (hu : u ∈ Icc 0 t) : observedDrift G t (u,x) = G u x := by
  have H : Tendsto (fun n => approximate G t n (u,x)) atTop (𝓝 (G u x)) := by
    refine ((h u hu.1).tendsto.comp (sample_limit hu.1)).congr' (Eventually.of_forall fun n => ?_)
    simp [approximate,min_eq_right ((sample_bounds n hu.1).1.2.trans hu.2)]
  unfold observedDrift
  have hr : Tendsto (fun n => (approximate G t n (u,x)).re) atTop (𝓝 (G u x).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp H
  have hi : Tendsto (fun n => (approximate G t n (u,x)).im) atTop (𝓝 (G u x).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp H
  rw [hr.limsup_eq,hi.limsup_eq,Complex.re_add_im]

def version (F G : ℝ → Ω → ℂ) (t : ℝ) (x : Ω) :=
  F t x - ∫ u in Ioc 0 t, observedDrift G t (u,x)

omit m in
theorem version_eq {x : Ω} (h : ContinuousOn (fun s => G s x) (Ici 0)) (ht : 0 ≤ t) :
    version F G t x = compensated F G t x := by
  rw [version,compensated,accumulated,intervalIntegral.integral_of_le ht]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  dsimp only
  rw [drift_eq h ⟨hu.1.le,hu.2⟩,max_eq_left hu.1.le]

theorem version_meas (hf : Observed ℱ F) (hg : Observed ℱ G) (t : ℝ≥0) :
    StronglyMeasurable[ℱ t] (version F G t) := by
  have H := hf (t:ℝ) t.val_nonneg
  rw [Real.toNNReal_coe] at H
  have K : ∀ u ∈ Icc 0 (t:ℝ), Measurable[ℱ t] (G u) := fun u hu =>
    (hg u hu.1).mono (ℱ.mono (Real.toNNReal_le_iff_le_coe.mpr hu.2)) le_rfl
  let _ := ℱ t
  exact H.stronglyMeasurable.sub
    ((drift_meas t.val_nonneg K).stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Ioc 0 (t:ℝ))))

variable [IsProbabilityMeasure P] [MetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E]

theorem local_chart_test (b : BoundedTest P F G) (hx : Observed ℱ X)
    (good : Set E) (loc : ∀ x ∈ good, LocalChart P ℱ X F G x)
    (hp : ∀ᵐ ω ∂P, ContinuousOn (fun s => X s ω) (Ici 0) ∧ ∀ t, 0 ≤ t → X t ω ∈ good)
    (hf : Observed ℱ F) (hg : Observed ℱ G) : LocalTest P ℱ F G := by
  have he (t : ℝ≥0) : version F G t =ᵐ[P] compensated F G t :=
    b.paths.mono fun _ hw => version_eq hw t.val_nonneg
  have hi (r : ℝ) (hr : 0 ≤ r) : Integrable (compensated F G r) P := by
    obtain ⟨C,hC,hb⟩ := b.bounded
    have hm : AEStronglyMeasurable (compensated F G r) P :=
      (((version_meas hf hg ⟨r,hr⟩).mono (ℱ.le _)).aestronglyMeasurable).congr (he ⟨r,hr⟩)
    exact (integrable_const (C+C*r)).mono' hm
      (hb.mono fun _ hw => comp_bound hw hC ⟨hr,le_rfl⟩)
  have H : Construction.Fair P ℱ (version F G) := by
    refine ⟨version_meas hf hg,fun t => (hi t t.val_nonneg).congr (he t).symm,?_⟩
    intro s t hst A ha
    rw [integral_congr_ae (ae_restrict_of_ae (he s)),integral_congr_ae (ae_restrict_of_ae (he t))]
    exact (local_event b hx good loc hp hi (s := ↑s) (T := ↑t) s.val_nonneg hst
      (by rw [Real.toNNReal_coe]; exact ha)).symm
  refine ⟨fun k _ => k,ae_of_all _ fun _ => tendsto_natCast_atTop_atTop,
    fun k t => version F G (min (t:ℝ) (k:ℝ)),fun k => ?_,?_⟩
  · simpa only [NNReal.coe_natCast] using! (H.stop k).martingale
  · filter_upwards [b.paths] with ω hw
    intro k t
    rw [NNReal.coe_min,NNReal.coe_natCast]
    exact version_eq hw (le_min t.val_nonneg (by positivity))

theorem chart_test (b : BoundedTest P F G) (hx : Observed ℱ X)
    (good : Set E) (loc : ∀ x ∈ good, ChartTest P ℱ X F G x)
    (hp : ∀ᵐ ω ∂P, ContinuousOn (fun s => X s ω) (Ici 0) ∧ ∀ t, 0 ≤ t → X t ω ∈ good)
    (hf : Observed ℱ F) (hg : Observed ℱ G) : LocalTest P ℱ F G := by
  exact local_chart_test b hx good (fun x h => (loc x h).localChart) hp hf hg

end FlagAreas.Patching
