module

public import FlagAreas.Manuscript.Endpoint

/-! A weakly continuous regular conditional distribution. We compare
probability measures on one set of full endpoint measure, simultaneously
for all frequencies and all Borel events. -/

open Filter Topology MeasureTheory Set ProbabilityTheory FlagAreas.Geometry FlagAreas.Area
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Manuscript

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin (n+1)}
    {X : ℝ → Ω → FullFlag (n+1)} {A : ℝ → Ω → State (n+1)}
    {x y : Coord (n+1)} {t : ℝ}

theorem measurable_family {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : E → ProbabilityMeasure (State n)} (h : Continuous ν) :
    Measurable (fun z => (ν z : Measure (State n))) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  refine MeasurableSet.induction_on_open
    (C := fun a _ => Measurable (fun z => (ν z : Measure (State n)) a)) ?_ ?_ ?_ s hs
  · intro U hU
    have hc : LowerSemicontinuous (fun z => (ν z : Measure (State n)) U) :=
      lowerSemicontinuous_iff_le_liminf.mpr fun z =>
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto (h.tendsto z) hU
    exact hc.measurable
  · intro a ha ih
    simp_rw [measure_compl ha (measure_ne_top _ _),measure_univ]
    exact measurable_const.sub ih
  · intro f hd hm ih
    simp_rw [measure_iUnion hd hm]
    exact Measurable.tsum (f := fun i z => (ν z : Measure (State n)) (f i)) ih

open scoped Classical in
def endpointKernel (hn : 0 < n) (hx : inside x) (ht : 0 < t) :
    Kernel (Coord (n+1)) (State (n+1)) where
  toFun y := if _ : y ∈ {y | inside y} then (endpointLaw x y t : Measure _) else Measure.dirac 0
  measurable' := (measurable_family (continuousOn_iff_continuous_domRestrict.mp
    (endpointLaw_cont hn hx ht))).dite measurable_const inside_meas

theorem endpointKernel_apply (hn : 0 < n) (hx : inside x) (ht : 0 < t) (hy : inside y) :
    endpointKernel hn hx ht y = (endpointLaw x y t : Measure _) := by
  simp [endpointKernel,hy]

instance endpointKernel_markov (hn : 0 < n) (hx : inside x) (ht : 0 < t) :
    IsMarkovKernel (endpointKernel hn hx ht) where
  isProbabilityMeasure y := by
    by_cases h : inside y
    · rw [endpointKernel_apply hn hx ht h]
      infer_instance
    · simp [endpointKernel,h]
      infer_instance

theorem WithArea.conditional_charFun (h : WithArea P ℱ r X A) (hn : 0 < n)
    (hx : inside x) (hi : ∀ᵐ ω ∂P, (X 0 ω).weights r = x) (ht : 0 < t)
    (v : State (n+1)) :
    let Y := flagWeights X r t
    ∀ᵐ ω ∂P, charFun (condDistrib (A t) Y P (Y ω)) v = frequency x (Y ω) t v := by
  intro Y
  have p := h.disintegration hn hx hi ht
  have hc : Continuous (phase (v : Coord (n+1))) := by unfold phase; fun_prop
  have H := condExp_ae_eq_integral_condDistrib p.radial p.angle.aemeasurable
    hc.stronglyMeasurable (Winding.phase_int (P := P) p.angle v)
  filter_upwards [H.symm.trans (p.cond v)] with ω e
  rw [charFun_apply]
  simpa [phase,PiLp.inner_apply,mul_comm] using e

theorem kernel_char_meas (K : Kernel (Coord n) (State n)) [IsMarkovKernel K] (v : State n) :
    Measurable (fun y => charFun (K y) v) := by
  have hc : Continuous (fun z : State n => Complex.exp (↑(inner ℝ z v) * Complex.I)) := by
    fun_prop
  simp_rw [charFun_apply]
  exact (hc.stronglyMeasurable.integral_kernel (κ := K)).measurable

omit [IsProbabilityMeasure P] in
theorem kernel_eq_map {Y : Ω → Coord n} (hm : Measurable Y)
    {K L : Kernel (Coord n) (State n)} [IsMarkovKernel K] [IsMarkovKernel L]
    (e : ∀ᵐ ω ∂P, K (Y ω) = L (Y ω)) : K =ᵐ[P.map Y] L := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq (State n)
  have he (k : ℕ) : ∀ᵐ y ∂P.map Y, charFun (K y) (d k) = charFun (L y) (d k) :=
    (ae_map_iff hm.aemeasurable (measurableSet_eq_fun
      (kernel_char_meas K (d k)) (kernel_char_meas L (d k)))).mpr
      (e.mono fun _ eq => congrArg (fun μ => charFun μ (d k)) eq)
  filter_upwards [ae_all_iff.mpr he] with y hy
  exact Measure.ext_of_charFun (hd.equalizer (by fun_prop) (by fun_prop) (funext hy))

theorem WithArea.conditional_law (h : WithArea P ℱ r X A) (hn : 0 < n)
    (hx : inside x) (hi : ∀ᵐ ω ∂P, (X 0 ω).weights r = x) (ht : 0 < t) :
    let Y := flagWeights X r t
    condDistrib (A t) Y P =ᵐ[P.map Y] endpointKernel hn hx ht := by
  intro Y
  have p := h.disintegration hn hx hi ht
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq (State (n+1))
  apply kernel_eq_map p.radial
  filter_upwards [p.interior,ae_all_iff.mpr (fun k => h.conditional_charFun hn hx hi ht (d k))]
    with ω hω e
  rw [endpointKernel_apply hn hx ht hω]
  apply Measure.ext_of_charFun
  rw [charFun_endpointLaw hn hx hω ht]
  exact hd.equalizer (by fun_prop) (frequency_cont hn hx hω ht) (funext e)

theorem WithArea.unique_law (h : WithArea P ℱ r X A) (hn : 0 < n)
    (hx : inside x) (hi : ∀ᵐ ω ∂P, (X 0 ω).weights r = x) (ht : 0 < t)
    {ν : Coord (n+1) → ProbabilityMeasure (State (n+1))}
    (hc : ContinuousOn ν {z | inside z})
    (he : condDistrib (A t) (flagWeights X r t) P =ᵐ[P.map (flagWeights X r t)]
      fun z => (ν z : Measure _)) (hy : inside y) : ν y = endpointLaw x y t := by
  have p := h.disintegration hn hx hi ht
  have e := ae_of_ae_map p.radial.aemeasurable (he.symm.trans (h.conditional_law hn hx hi ht))
  refine tendsto_nhds_unique_of_frequently_eq (hc y hy).tendsto
    (endpointLaw_cont hn hx ht y hy).tendsto ?_
  intro hne
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp hne
  have hz : P (Winding.neighborhood (flagWeights X r t) y ε) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [e,p.interior] with ω eq hω hm
    rw [endpointKernel_apply hn hx ht hω] at eq
    exact hball ⟨hm,hω⟩ (Subtype.ext eq)
  have hpos := h.support hn hx hi ht hy hε
  simp [measureReal_def,hz] at hpos

/-- Line 907. All frequencies use one conditional probability kernel.
At *each* interior endpoint the law is the weak limit under conditioning
on shrinking balls, and is uniquely determined by weak continuity. -/
theorem WithArea.endpoint_distribution (h : WithArea P ℱ r X A) (hn : 0 < n)
    (hx : inside x) (hi : ∀ᵐ ω ∂P, (X 0 ω).weights r = x) (ht : 0 < t) :
    let Y := flagWeights X r t
    let K := endpointKernel hn hx ht
    let μ := fun y => endpointLaw x y t
    (condDistrib (A t) Y P =ᵐ[P.map Y] K) ∧ ContinuousOn μ {z | inside z} ∧
    ∀ y, inside y →
      K y = (μ y : Measure _) ∧
      (∀ u : State (n+1), charFun (K y) u = ↑(transform u x y t) ∧
        0 < transform u x y t ∧ transform u x y t ≤ 1) ∧
      (∀ ε : ℕ → ℝ, (∀ j, 0 < ε j) → Tendsto ε atTop (𝓝 0) →
        ∃ ν : ℕ → ProbabilityMeasure (State (n+1)),
          (∀ j, (ν j : Measure _) = (ProbabilityTheory.cond P (Y ⁻¹' Metric.ball y (ε j))).map (A t)) ∧
          Tendsto ν atTop (𝓝 (μ y))) ∧
      ∀ ν : Coord (n+1) → ProbabilityMeasure (State (n+1)),
        ContinuousOn ν {z | inside z} →
        (condDistrib (A t) Y P =ᵐ[P.map Y] fun z => (ν z : Measure _)) → ν y = μ y := by
  intro Y K μ
  refine ⟨h.conditional_law hn hx hi ht,endpointLaw_cont hn hx ht,fun y hy =>
    ⟨endpointKernel_apply hn hx ht hy,fun u => ⟨?_,transform_bounds hn hx hy ht u⟩,
      fun ε hε he => ⟨_,fun j => rfl,h.shrinking_balls hn hx hi ht hy ε hε he⟩,
      fun _ hc he => h.unique_law hn hx hi ht hc he hy⟩⟩
  rw [show K y = _ from endpointKernel_apply hn hx ht hy,charFun_endpointLaw hn hx hy ht]
  rfl

end FlagAreas.Manuscript
