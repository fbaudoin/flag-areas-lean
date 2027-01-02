module

public import FlagAreas.TwoPoint.Unique
public import FlagAreas.TwoPoint.Flag
public import FlagAreas.Transport.Main

/-! Conditional characteristic functions for a prescribed flag process. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Dirichlet
open scoped FlagAreas.Normal NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.TwoPoint

open Area

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin n} {W : FullFlag n}
    {X : ℝ → Ω → FullFlag n} {A : ℝ → Ω → State n} {t : ℝ}

theorem given_congr {Y Z : Ω → Coord n} (hy : Measurable Y) (hz : Measurable Z)
    (he : Y =ᵐ[P] Z) (f : Ω → ℂ) :
    P[f | given Y] =ᵐ[P] P[f | given Z] := by
  by_cases hf : Integrable f P
  case neg => simp [condExp_of_not_integrable hf]
  apply ae_eq_condExp_of_forall_setIntegral_eq hz.comap_le hf
    (fun _ _ _ => integrable_condExp.integrableOn)
  · rintro _ ⟨D,hD,rfl⟩ _
    have H : MeasurableSet[given Y] (Y ⁻¹' D) := ⟨D,hD,rfl⟩
    have K : Z ⁻¹' D =ᵐ[P] Y ⁻¹' D := he.mono fun _ hx => by simp [hx]
    rw [Measure.restrict_congr_set K,setIntegral_condExp hy.comap_le hf H]
  have H : StronglyMeasurable[given Y] P[f | given Y] := stronglyMeasurable_condExp
  obtain ⟨k,hk,h⟩ := H.exists_eq_measurable_comp
  rw [h]
  exact ⟨k ∘ Z,hk.comp_measurable (Measurable.of_comap_le le_rfl),
    he.mono fun _ hx => congrArg k hx⟩

/-- Section 4.3 for any diffusion with a prescribed starting flag and area
given by stochastic sums. The last clause characterizes the formula at every
interior endpoint, even though conditional expectations are defined a.s. -/
theorem prescribed (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω = W) (hw : W ∈ Normal.interior r)
    (hs : AllSums P r (flagCoordinates X r) A) (ht : 0 < t) (u : Coord n) :
    let x := W.weights r
    let Y := flagWeights X r t
    let F := fun y => value u t (x,y)
    ContinuousOn F {y | inside y} ∧
    (P[fun ω => phase u (A t ω) | given Y] =ᵐ[P] fun ω => F (Y ω)) ∧
    (∀ y, inside y → F y = ↑(Bridge.ratio u x y (rate u) t)) ∧
    ∀ f : Coord n → ℂ, Measurable f → ContinuousOn f {y | inside y} →
      (P[fun ω => phase u (A t ω) | given Y] =ᵐ[P] fun ω => f (Y ω)) →
      EqOn f F {y | inside y} := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨V,rfl⟩ := flag_surjective W
  have hv := (Normal.in_chart V r).mp hw
  obtain ⟨U,a⟩ := Transport.exists_lift p (W := fun _ => V) measurable_const
    (hi.mono fun _ h => h.symm)
  have ha : AllSums P r (flagCoordinates (projection U) r) A := by
    intro T hT M b j
    apply (hs T hT M b j).congr_left
    intro N
    filter_upwards [a.over] with ω hω
    apply partitionSum_congr b M hT
    intro s h
    simp only [flagCoordinates,hω s h.1]
  have H := horizontal_conditional hn hv P.toProbabilityMeasure a.frame a.start a.matrix ha.left
  have hx : inside (weights V r) := ⟨Geometry.weight_pos V r hv, weights_sum V r⟩
  have hm : Measurable (flagWeights (projection U) r t) := by
    have e : flagWeights (projection U) r t = massPath (rowPath U r) t := by
      funext ω
      rw [flagWeights,projection,flag_weights]
      rfl
    rw [e]
    exact masses_meas a.frame r ht.le
  have hm' : Measurable (flagWeights X r t) :=
    (Normal.pivot_cont r).measurable.comp (p.observed ht.le)
  have he : flagWeights X r t =ᵐ[P] flagWeights (projection U) r t :=
    a.over.mono fun ω hω => by simp only [flagWeights,hω t ht.le]
  have hy : ∀ᵐ ω ∂P, inside (flagWeights (projection U) r t ω) :=
    (ae_map_iff hm.aemeasurable inside_meas).mp (law_inside H.1 (by omega) hx.simplex ht)
  have eq := given_congr hm' hm he (fun ω => phase u (A t ω))
  simp only [flag_weights]
  refine ⟨value_continuous hn hx ht u,eq.trans ((fixed hn hx H ht hy u).trans ?_),
    fun _ h => value_eq u t hx h,?_⟩
  · exact he.mono fun _ h => congrArg (fun y => value u t (weights V r,y)) h.symm
  intro f hf hc hf' y h
  exact (unique_version hn hx ht H hm hf hc
    (eq.symm.trans (hf'.trans (he.mono fun _ e => congrArg f e))) h).trans
      (value_eq u t hx h).symm

end FlagAreas.TwoPoint
