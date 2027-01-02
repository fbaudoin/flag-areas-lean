module

public import FlagAreas.Manuscript.Transform
public import FlagAreas.Bridge.Levy
public import FlagAreas.Variation.Motion

/-! The conditional distribution of the area, including exceptional interior
endpoints, via shrinking balls and convergence of probability measures. -/

open Filter Topology MeasureTheory Set ProbabilityTheory FlagAreas.Geometry FlagAreas.Area
open FlagAreas.Dirichlet FlagAreas.Endpoint FlagAreas.SkewProduct
open scoped NNReal Matrix.Norms.Operator FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Manuscript

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin (n+1)}
    {X : ℝ → Ω → FullFlag (n+1)} {A : ℝ → Ω → State (n+1)}
    {W : FullFlag (n+1)} {x : Coord (n+1)}

/-- The conditional expectation evaluated at the actual endpoint. -/
theorem WithArea.endpoint (h : WithArea P ℱ r X A) (hn : 0 < n)
    (hi : ∀ᵐ ω ∂P, (X 0 ω).weights r = x)
    {t : ℝ} (ht : 0 < t) (u : Coord (n+1)) :
    let Y := flagWeights X r t
    P[fun ω => phase u (A t ω) | given Y] =ᵐ[P] fun ω => ↑(transform u x (Y ω) t) := by
  obtain ⟨ω,e,g⟩ := (hi.and h.initial).exists
  have hx : inside x := e ▸ And.intro g (Variation.sum_one r (X 0 ω))
  obtain ⟨⟨f,hf⟩,eq⟩ := conditional_transform hn h.diffusion hx hi h.integral ht u
  refine hf.2.2.trans ?_
  filter_upwards [h.diffusion.random_nonexit h.initial] with w hw
  exact (eq f hf _ ⟨hw t ht.le,Variation.sum_one r (X t w)⟩).1

variable {y : Coord (n+1)} {t : ℝ}

omit [IsProbabilityMeasure P] in
theorem WithArea.meas (h : WithArea P ℱ r X A) (s : ℝ≥0) : Measurable (A s) :=
  (h.adapted s).mono (ℱ.le s) le_rfl

theorem WithArea.support (h : WithArea P ℱ r X A) (hn : 0 < n)
    (hx : inside x) (hi : ∀ᵐ ω ∂P, (X 0 ω).weights r = x)
    (ht : 0 < t) (hy : inside y) {ε : ℝ} (hε : 0 < ε) :
    0 < P.real (Winding.neighborhood (flagWeights X r t) y ε) := by
  obtain ⟨R,_,T,V,hv,e,q,hq,h0,H⟩ := reference_row (by omega) h.diffusion h.initial hi
    (h.ito hn) h.continuous
  have hc := horizontal_conditional (by omega) hv R q h0 hq
    (horizontal_partition_limit (by omega) hv R q h0 hq).1.left
  have he : flagWeights (projection T) r = massPath (rowPath T r) := by
    funext s ω
    rw [flagWeights,projection,flag_weights]
    rfl
  rw [e,he] at hc
  let f := fun z : Pairs (n+1) => (z ⟨t,ht.le⟩).1
  have hm : Measurable f := measurable_fst.comp (measurable_pi_apply _)
  have hg : Measurable (Berger.polarTrace (rowPath T r)) := by
    rw [Berger.polar_eq]
    exact Berger.polarRead_meas.comp (row_meas q r)
  have a := congrArg (Measure.map f) H
  rw [Measure.map_map hm (pair_meas h.diffusion r h.meas),Measure.map_map hm hg] at a
  change P.map (flagWeights X r t) = (R : Measure _).map (massPath (rowPath T r) t) at a
  have b := ball_pos hc.1 (by omega) hx.simplex ht hy.simplex hε
  change 0 < ((R : Measure _).map (massPath (rowPath T r) t)).real (Metric.ball y ε) at b
  have hm' : Measurable (flagWeights X r t) :=
    (Normal.pivot_cont r).measurable.comp (h.diffusion.observed ht.le)
  rwa [← a,measureReal_def,Measure.map_apply hm' measurableSet_ball] at b

def frequency (x y : Coord (n+1)) (t : ℝ) (v : State (n+1)) : ℂ :=
  ↑(transform v x y t)

theorem frequency_eq (hn : 0 < n) (hx : inside x) (hy : inside y) (ht : 0 < t)
    (v : State (n+1)) : frequency x y t v = TwoPoint.value v t (x,y) := by
  rw [frequency,transform_eq hx hy,TwoPoint.value_display hn hx hy ht]

theorem frequency_cont (hn : 0 < n) (hx : inside x) (hy : inside y) (ht : 0 < t) :
    Continuous (frequency x y t) := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  have hu := (Bridge.coords_cont (n+1)).tendsto v
  have hr := ((Bridge.rate_cont (n+1)).tendsto _).comp hu
  have eq : frequency x y t =
      fun w : State (n+1) => (↑(Bridge.ratio w x y (rate w) t) : ℂ) := by
    funext w
    rw [frequency_eq hn hx hy ht,TwoPoint.value_eq _ _ hx hy]
  rw [eq]
  exact (Complex.continuous_ofReal.tendsto _).comp
    (Bridge.ratio_limit (by omega) hu tendsto_const_nhds tendsto_const_nhds hr tendsto_const_nhds
      hx hy ht (.of_forall fun _ => hx) (.of_forall fun _ => hy))

theorem WithArea.disintegration (h : WithArea P ℱ r X A) (hn : 0 < n)
    (hx : inside x) (hi : ∀ᵐ ω ∂P, (X 0 ω).weights r = x) (ht : 0 < t) :
    Winding.Transform P (flagWeights X r t) (A t) (fun u y => frequency x y t u) := by
  refine ⟨(Normal.pivot_cont r).measurable.comp (h.diffusion.observed ht.le),
    h.meas ⟨t,ht.le⟩,?_,fun _ hy _ hε => h.support hn hx hi ht hy hε,?_,
    fun u => h.endpoint hn hi ht u⟩
  · filter_upwards [h.diffusion.random_nonexit h.initial] with ω hw
    exact ⟨hw t ht.le,Variation.sum_one r (X t ω)⟩
  intro u
  exact (TwoPoint.value_continuous (by omega) hx ht u).congr
    fun _ hy => frequency_eq hn hx hy ht u

theorem exists_frequency_law (hn : 0 < n) (hx : inside x) (hy : inside y) (ht : 0 < t) :
    ∃ μ : ProbabilityMeasure (State (n+1)), charFun μ = frequency x y t := by
  let z : Row (n+1) := fun i => ↑(Real.sqrt (x i))
  have he : masses z = x := by
    funext j
    simp [masses,z,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hx.1 j).le]
  have hz : Berger.OnSphere z := by
    change ∑ j, masses z j = 1
    rw [he,hx.2]
  obtain ⟨V,hV⟩ := Berger.completion (Fin.last n) hz
  obtain ⟨μ,X,p,hi⟩ := Normal.exists_diffusion (flag V)
  have hw : ∀ᵐ ω ∂(μ : Measure _), (X 0 ω).weights (Fin.last n) = x := by
    filter_upwards [hi] with ω h
    rw [h,flag_weights]
    change masses (V (Fin.last n)) = x
    rw [hV,he]
  obtain ⟨A,h⟩ := area_exists hn p (interior_of_masses hx.1 hw)
  obtain ⟨ν,hν,_⟩ := Bridge.endpoint_probability (h.disintegration hn hx hw ht)
    hy (frequency_cont hn hx hy ht).continuousAt
  exact ⟨ν,funext hν⟩

open scoped Classical in
/-- The probability law with the given characteristic function.
The arbitrary fallback is never used at positive time in the interior. -/
def endpointLaw (x y : Coord (n+1)) (t : ℝ) : ProbabilityMeasure (State (n+1)) :=
  if h : ∃ μ : ProbabilityMeasure (State (n+1)), charFun μ = frequency x y t then
    h.choose
  else ⟨Measure.dirac 0,inferInstance⟩

theorem charFun_endpointLaw (hn : 0 < n) (hx : inside x) (hy : inside y) (ht : 0 < t) :
    charFun (endpointLaw x y t) = frequency x y t := by
  have h := exists_frequency_law hn hx hy ht
  have he : endpointLaw x y t = h.choose := by
    unfold endpointLaw
    exact dite_eq_left h
  rw [he]
  exact h.choose_spec

theorem WithArea.shrinking_balls (h : WithArea P ℱ r X A) (hn : 0 < n)
    (hx : inside x) (hi : ∀ᵐ ω ∂P, (X 0 ω).weights r = x)
    (ht : 0 < t) (hy : inside y)
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun j => Bridge.ballLaw (h.disintegration hn hx hi ht) hy (ε j) (hε j))
      atTop (𝓝 (endpointLaw x y t)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  rw [charFun_endpointLaw hn hx hy ht]
  intro v
  simp_rw [Bridge.ball_char]
  exact ((h.disintegration hn hx hi ht).limit v hy).comp
    (tendsto_nhdsWithin_iff.mpr ⟨he,.of_forall hε⟩)

/-- Joint weak continuity in both masses and elapsed time. -/
theorem endpointLaw_limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {U V : α → Coord (n+1)} {T : α → ℝ}
    (hn : 0 < n) (hx : inside x) (hy : inside y) (ht : 0 < t)
    (hu : Tendsto U l (𝓝 x)) (hv : Tendsto V l (𝓝 y)) (hs : Tendsto T l (𝓝 t))
    (hU : ∀ᶠ i in l, inside (U i)) (hV : ∀ᶠ i in l, inside (V i)) :
    Tendsto (fun i => endpointLaw (U i) (V i) (T i)) l (𝓝 (endpointLaw x y t)) := by
  refine tendsto_iff_seq_tendsto.mpr fun a ha => ?_
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro v
  rw [charFun_endpointLaw hn hx hy ht,frequency_eq hn hx hy ht,TwoPoint.value_eq _ _ hx hy]
  have H := Bridge.ratio_limit (by omega : 2 ≤ n+1) (tendsto_const_nhds (x := (v : Coord (n+1))))
    hu hv (tendsto_const_nhds (x := rate v)) hs hx hy ht hU hV
  refine ((Complex.continuous_ofReal.tendsto _).comp (H.comp ha)).congr' ?_
  filter_upwards [ha.eventually hU,ha.eventually hV,ha.eventually (hs.eventually (lt_mem_nhds ht))]
    with j h₁ h₂ h₃
  change _ = charFun (endpointLaw (U (a j)) (V (a j)) (T (a j))) v
  rw [charFun_endpointLaw hn h₁ h₂ h₃,frequency_eq hn h₁ h₂ h₃,TwoPoint.value_eq _ _ h₁ h₂]
  rfl

theorem endpointLaw_cont (hn : 0 < n) (hx : inside x) (ht : 0 < t) :
    ContinuousOn (fun y => endpointLaw x y t) {y | inside y} :=
  fun _ hy => endpointLaw_limit hn hx hy ht tendsto_const_nhds nhdsWithin_le_nhds
    tendsto_const_nhds (.of_forall fun _ => hx) self_mem_nhdsWithin

end FlagAreas.Manuscript
