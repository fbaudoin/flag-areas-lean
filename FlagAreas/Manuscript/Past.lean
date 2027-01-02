module

public import FlagAreas.Manuscript.Kernel
public import FlagAreas.TwoPoint.Past

/-! The area increment given the entire past and the final masses.
Both masses are now random. -/

open Filter Topology MeasureTheory Set ProbabilityTheory FlagAreas.Geometry FlagAreas.Area
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Manuscript

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin (n+1)}
    {X : ℝ → Ω → FullFlag (n+1)} {A : ℝ → Ω → State (n+1)} {t : ℝ}

theorem pair_cont (hn : 0 < n) (ht : 0 < t) :
    ContinuousOn (fun p : TwoPoint.Pair (n+1) => endpointLaw p.1 p.2 t)
      (TwoPoint.domain (n+1)) := by
  intro p hp
  exact endpointLaw_limit hn hp.1 hp.2 ht continuous_fst.continuousWithinAt
    continuous_snd.continuousWithinAt tendsto_const_nhds
    (eventually_mem_nhdsWithin.mono fun _ h => h.1)
    (eventually_mem_nhdsWithin.mono fun _ h => h.2)

open scoped Classical in
def pairKernel (hn : 0 < n) (ht : 0 < t) :
    Kernel (TwoPoint.Pair (n+1)) (State (n+1)) where
  toFun p := if _ : p ∈ TwoPoint.domain (n+1) then
    (endpointLaw p.1 p.2 t : Measure _) else Measure.dirac 0
  measurable' := (measurable_family (continuousOn_iff_continuous_domRestrict.mp
    (pair_cont hn ht))).dite measurable_const (inside_meas.prod inside_meas)

theorem pairKernel_apply (hn : 0 < n) (ht : 0 < t) {x y : Coord (n+1)}
    (hx : inside x) (hy : inside y) :
    pairKernel hn ht (x,y) = (endpointLaw x y t : Measure _) := by
  simp [pairKernel,TwoPoint.domain,hx,hy]

instance pairKernel_markov (hn : 0 < n) (ht : 0 < t) :
    IsMarkovKernel (pairKernel hn ht) where
  isProbabilityMeasure p := by
    by_cases h : p ∈ TwoPoint.domain (n+1)
    · rw [pairKernel_apply hn ht h.1 h.2]
      infer_instance
    · simp [pairKernel,h]
      infer_instance

/-- The extra observation is a single vector, the final mass vector. -/
abbrev pastEndpoint (ℱ : Filtration ℝ≥0 m) (Y : ℝ → Ω → Coord n) (s : ℝ≥0) (t : ℝ) :=
  ℱ s ⊔ given (Y (s+t))

def incrementLaw (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 m)
    (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) (s : ℝ≥0) (t : ℝ) :
    @Kernel Ω (State n) (pastEndpoint ℱ Y s t) _ :=
  @condDistrib Ω Ω (State n) _ _ _ m (pastEndpoint ℱ Y s t) (TwoPoint.change s A t) id P _

omit [IsProbabilityMeasure P] in
theorem WithArea.masses_meas (h : WithArea P ℱ r X A) {v : ℝ} (hv : 0 ≤ v) :
    Measurable (flagWeights X r v) :=
  (Normal.pivot_cont r).measurable.comp (h.diffusion.observed hv)

omit [IsProbabilityMeasure P] in
theorem WithArea.past_le (h : WithArea P ℱ r X A) (s : ℝ≥0) (ht : 0 < t) :
    pastEndpoint ℱ (flagWeights X r) s t ≤ m :=
  sup_le (ℱ.le s) (h.masses_meas (add_nonneg s.coe_nonneg ht.le)).comap_le

theorem WithArea.past_law (h : WithArea P ℱ r X A) (hn : 0 < n) (s : ℝ≥0) (ht : 0 < t) :
    let Y := flagWeights X r
    ∀ᵐ ω ∂P, incrementLaw P ℱ Y A s t ω = pairKernel hn ht (Y s ω,Y (s+t) ω) := by
  intro Y
  have hm : @Measurable Ω Ω m (pastEndpoint ℱ Y s t) id :=
    fun _ e => h.past_le s ht _ e
  have ha : Measurable (TwoPoint.change s A t) :=
    (h.meas ⟨s+t,add_nonneg s.coe_nonneg ht.le⟩).sub (h.meas s)
  have he (v : State (n+1)) : ∀ᵐ ω ∂P, charFun (incrementLaw P ℱ Y A s t ω) v =
      TwoPoint.value v t (Y s ω,Y (s+t) ω) := by
    have hc : Continuous (phase (v : Coord (n+1))) := by unfold phase; fun_prop
    have H := condExp_ae_eq_integral_condDistrib hm ha.aemeasurable
      hc.stronglyMeasurable (Winding.phase_int (P := P) ha v)
    rw [MeasurableSpace.comap_id] at H
    have e := TwoPoint.past (by omega) h.diffusion h.initial
      (fun T hT M a j => by rw [← areaSum_eq];exact h.partitions hn a T hT M j)
      h.continuous h.meas s ht v
    filter_upwards [H.symm.trans e] with ω eq
    rw [charFun_apply]
    simpa [incrementLaw,phase,PiLp.inner_apply,mul_comm] using eq
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq (State (n+1))
  filter_upwards [ae_all_iff.mpr (fun k => he (d k)),h.diffusion.random_nonexit h.initial]
    with ω e g
  have hx : inside (Y s ω) := ⟨g s s.coe_nonneg,Variation.sum_one _ _⟩
  have hy : inside (Y (s+t) ω) := ⟨g _ (add_nonneg s.coe_nonneg ht.le),Variation.sum_one _ _⟩
  rw [pairKernel_apply hn ht hx hy]
  have : IsProbabilityMeasure (incrementLaw P ℱ Y A s t ω) := by unfold incrementLaw;infer_instance
  apply Measure.ext_of_charFun
  rw [charFun_endpointLaw hn hx hy ht]
  exact hd.equalizer (by fun_prop) (frequency_cont hn hx hy ht)
    (funext fun k => (e k).trans (frequency_eq hn hx hy ht (d k)).symm)

end FlagAreas.Manuscript
