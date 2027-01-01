module

public import FlagAreas.TwoPoint.Ratio

/-! A bounded test of the joint distribution of the endpoints and area. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Dirichlet
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.TwoPoint

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {u x y : Coord n} {t : ℝ}

abbrev Data (n : ℕ) := Pair n × State n

def test (u : Coord n) (t : ℝ) (E : Set (Pair n)) (z : Data n) : ℂ :=
  E.indicator (fun p => phase u z.2 - value u t p) z.1

variable {E : Set (Pair n)} {D : Ω → Data n}

theorem test_meas (hn : 2 ≤ n) (u : Coord n) (ht : 0 < t) (he : MeasurableSet E) :
    Measurable (test u t E) := by
  have H : Measurable (phase u) := by unfold phase; fun_prop
  have eq : test u t E = (Prod.fst ⁻¹' E).indicator
      (fun z : Data n => phase u z.2 - value u t z.1) := by
    funext z
    by_cases h : z.1 ∈ E <;> simp [test,h]
  rw [eq]
  exact ((H.comp measurable_snd).sub ((value_meas hn u ht).comp measurable_fst)).indicator
    (measurable_fst he)

theorem test_int [IsFiniteMeasure P] (hn : 2 ≤ n) (u : Coord n) (ht : 0 < t)
    (he : MeasurableSet E) (hd : Measurable D) :
    Integrable (fun ω => test u t E (D ω)) P := by
  refine (integrable_const (2:ℝ)).mono' ((test_meas hn u ht he).comp hd).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  unfold test
  by_cases hx : (D ω).1 ∈ E
  · rw [indicator_of_mem hx]
    apply (norm_sub_le _ _).trans
    rw [phase,Complex.norm_exp_ofReal_mul_I]
    linarith [value_bound hn u ht (D ω).1]
  simp [hx]

variable [IsProbabilityMeasure P]

theorem fixed_test (hn : 2 ≤ n) (hx : inside x) (h : ConditionalArea P x Y A)
    (ht : 0 < t) (hy : ∀ᵐ ω ∂P, inside (Y t ω)) (u : Coord n)
    (hm : Measurable (Y t)) (ha : Measurable (A t)) (he : MeasurableSet E) :
    ∫ ω, test u t E ((x,Y t ω),A t ω) ∂P = 0 := by
  let f := fun ω => phase u (A t ω)
  let S := (fun z => (x,z)) ⁻¹' E
  have hs : MeasurableSet S := (measurable_const.prodMk measurable_id) he
  have hg : MeasurableSet[given (Y t)] (Y t ⁻¹' S) := ⟨S,hs,rfl⟩
  have hi : Integrable f P := by
    refine (integrable_const (1:ℝ)).mono' ?_ (.of_forall fun _ =>
      (Complex.norm_exp_ofReal_mul_I _).le)
    exact ((show Measurable (phase u) by unfold phase; fun_prop).comp ha).aestronglyMeasurable
  have eq : (fun ω => test u t E ((x,Y t ω),A t ω)) =ᵐ[P]
      (Y t ⁻¹' S).indicator (f - P[f | given (Y t)]) := by
    filter_upwards [fixed hn hx h ht hy u] with ω hw
    by_cases hz : (x,Y t ω) ∈ E <;> simp [test,S,f,hw,hz]
  rw [integral_congr_ae eq,integral_indicator (hm hs),
    integral_sub' hi.integrableOn integrable_condExp.integrableOn,
    setIntegral_condExp hm.comap_le hi hg,sub_self]

def ends (Y : ℝ → Ω → Coord n) (t : ℝ) (ω : Ω) : Pair n := (Y 0 ω,Y t ω)

def observation (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) (t : ℝ) (ω : Ω) : Data n :=
  (ends Y t ω,A t ω)

def Formula (P : Measure Ω) (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) : Prop :=
  ∀ t, 0 < t → ∀ u : Coord n,
    P[fun ω => phase u (A t ω) | MeasurableSpace.comap (ends Y t) inferInstance] =ᵐ[P]
      fun ω => value u t (ends Y t ω)

theorem conditional (hn : 2 ≤ n) (ht : 0 < t) (u : Coord n)
    (hy : Measurable (ends Y t)) (ha : Measurable (A t))
    (h : ∀ E, MeasurableSet E → ∫ ω, test u t E (observation Y A t ω) ∂P = 0) :
    P[fun ω => phase u (A t ω) | MeasurableSpace.comap (ends Y t) inferInstance] =ᵐ[P]
      fun ω => value u t (ends Y t ω) := by
  let f := fun ω => phase u (A t ω)
  let g := value u t ∘ ends Y t
  have hi : Integrable f P := by
    refine (integrable_const (1:ℝ)).mono' ?_ (.of_forall fun _ =>
      (Complex.norm_exp_ofReal_mul_I _).le)
    exact ((show Measurable (phase u) by unfold phase; fun_prop).comp ha).aestronglyMeasurable
  have hg : Integrable g P := (integrable_const (1:ℝ)).mono'
    ((value_meas hn u ht).comp hy).aestronglyMeasurable
    (.of_forall fun _ => value_bound hn u ht _)
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hy.comap_le hi (fun _ _ _ => hg.integrableOn)
  · rintro _ ⟨E,he,rfl⟩ _
    have eq : (fun ω => test u t E (observation Y A t ω)) = (ends Y t ⁻¹' E).indicator (f - g) := by
      funext ω
      by_cases hz : ends Y t ω ∈ E <;> simp [test,observation,f,g,hz]
    have H := h E he
    rw [eq,integral_indicator (hy he),integral_sub' hi.integrableOn hg.integrableOn,
      sub_eq_zero] at H
    exact H.symm
  exact ((value_meas hn u ht).comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

end FlagAreas.TwoPoint
