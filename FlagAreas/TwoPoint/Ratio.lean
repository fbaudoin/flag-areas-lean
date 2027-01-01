module

public import FlagAreas.Bridge.Continuity
public import FlagAreas.ConditionalArea
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! The area transform as a measurable function of both radial endpoints. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Dirichlet
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.TwoPoint

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {u x y : Coord n} {t : ℝ}

abbrev Pair (n : ℕ) := Coord n × Coord n

def domain (n : ℕ) : Set (Pair n) := {x | inside x} ×ˢ {y | inside y}

open scoped Classical in
def value (u : Coord n) (t : ℝ) : Pair n → ℂ :=
  (domain n).piecewise (fun z => ↑(Bridge.ratio u z.1 z.2 (rate u) t)) (fun _ => 0)

theorem value_eq (u : Coord n) (t : ℝ) (hx : inside x) (hy : inside y) :
    value u t (x,y) = ↑(Bridge.ratio u x y (rate u) t) :=
  by simp [value,Set.piecewise,show (x,y) ∈ domain n from ⟨hx,hy⟩]

theorem value_meas (hn : 2 ≤ n) (u : Coord n) (ht : 0 < t) : Measurable (value u t) := by
  classical
  unfold value
  refine ContinuousOn.measurable_piecewise ?_ continuous_const.continuousOn
    (inside_meas.prod inside_meas)
  intro z hz
  have H : ∀ᶠ p in 𝓝[domain n] z, p ∈ domain n := self_mem_nhdsWithin
  exact (Bridge.ratio_limit hn tendsto_const_nhds
    (continuous_fst.continuousWithinAt) (continuous_snd.continuousWithinAt)
    tendsto_const_nhds tendsto_const_nhds hz.1 hz.2 ht
    (H.mono fun _ hp => hp.1) (H.mono fun _ hp => hp.2)).ofReal

variable [IsProbabilityMeasure P]

theorem fixed (hn : 2 ≤ n) (hx : inside x) (h : ConditionalArea P x Y A)
    (ht : 0 < t) (hy : ∀ᵐ ω ∂P, inside (Y t ω)) (u : Coord n) :
    P[fun ω => phase u (A t ω) | given (Y t)] =ᵐ[P] fun ω => value u t (x,Y t ω) := by
  obtain ⟨Q,hQ,H⟩ := h.2 u
  refine (H t ht).2.2.trans ?_
  filter_upwards [hy] with ω hω
  rw [value_eq u t hx hω,Bridge.formula_eq hQ h.1 (by omega) hx hω ht]

theorem fixed_bound (hn : 2 ≤ n) (hx : inside x) (h : ConditionalArea P x Y A)
    (ht : 0 < t) (hy : ∀ᵐ ω ∂P, inside (Y t ω)) (u : Coord n) :
    ∀ᵐ ω ∂P, ‖value u t (x,Y t ω)‖ ≤ 1 := by
  have H : ∀ᵐ ω ∂P, ‖phase u (A t ω)‖ ≤ 1 :=
    .of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  filter_upwards [fixed hn hx h ht hy u,
    ae_bdd_norm_condExp_of_ae_bdd_norm (m := given (Y t)) H] with ω he hb
  exact he ▸ hb

open Construction Area

theorem realization (hn : 2 ≤ n) (hx : inside x) (ht : 0 < t) :
    ∃ (P : ProbabilityMeasure (Sample n)) (Y : ℝ → Sample n → Coord n)
      (A : ℝ → Sample n → State n), ConditionalArea P x Y A ∧ Measurable (Y t) ∧
        ∀ᵐ ω ∂(P : Measure _), inside (Y t ω) := by
  let z : Row n := fun i => ↑(Real.sqrt (x i))
  have he : masses z = x := by
    funext j
    rw [masses]
    simp only [z,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hx.1 j).le]
  have hz : Berger.OnSphere z := by
    change ∑ j, masses z j = 1
    rw [he,hx.2]
  let r : Fin n := ⟨0,by omega⟩
  obtain ⟨V,hV⟩ := Berger.completion r hz
  have hv : InChart V r := by
    intro j
    rw [hV]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hx.1 j)).ne'
  have hw : weights V r = x := by change masses (V r) = x;rw [hV,he]
  have : NeZero n := ⟨by omega⟩
  obtain ⟨Q,U,p,i,hp⟩ := matrix_solution V horizontalDir_skew
  have H := horizontal_conditional hn hv Q p i hp (horizontal_partition_limit hn hv Q p i hp).1.left
  rw [hw] at H
  refine ⟨Q,_,_,H,?_,?_⟩
  · have hm := Gaussian.masses_obs p r t ht.le
    rw [show flagWeights (projection U) r t = massPath (rowPath U r) t by
      funext ω;rw [flagWeights,projection,flag_weights];rfl]
    exact hm.mono ((Construction.history (Q : Measure (Sample n))).le _) le_rfl
  filter_upwards [hp.nonexit (fun W => horizontal_data W r) hn hv p.paths i] with ω hω
  rw [flagWeights,projection,flag_weights]
  exact ⟨weight_pos _ _ (hω t ht.le),weights_sum _ _⟩

theorem value_bound (hn : 2 ≤ n) (u : Coord n) (ht : 0 < t) (z : Pair n) :
    ‖value u t z‖ ≤ 1 := by
  classical
  by_cases hz : z ∈ domain n
  case neg => simp [value,Set.piecewise,hz]
  obtain ⟨x,y⟩ := z
  have hx : inside x := hz.1
  have hy : inside y := hz.2
  obtain ⟨Q,Y,A,h,hm,hi⟩ := realization hn hx ht
  obtain ⟨R,hR,H⟩ := h.2 u
  have H' := fixed_bound hn hx h ht hi u
  rw [value_eq u t hx hy,← Bridge.formula_eq hR h.1 (by omega) hx hy ht,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ((H t ht).2.1 _ hy)]
  apply extend_le h.1 (by omega) hx.simplex ht (H t ht).1 _ hy
  have K : ∀ᵐ z ∂(Q : Measure _).map (Y t), ‖value u t (x,z)‖ ≤ 1 :=
    (ae_map_iff hm.aemeasurable (measurableSet_le ((value_meas hn u ht).comp
      (measurable_const.prodMk measurable_id)).norm measurable_const)).mpr H'
  filter_upwards [K,law_inside h.1 (by omega) hx.simplex ht] with z hw hz
  rw [value_eq u t hx hz,← Bridge.formula_eq hR h.1 (by omega) hx hz ht,
    Complex.norm_real,Real.norm_eq_abs] at hw
  exact le_trans (le_abs_self _) hw

end FlagAreas.TwoPoint
