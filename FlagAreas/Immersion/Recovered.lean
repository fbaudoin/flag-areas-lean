module

public import FlagAreas.Immersion.Lift

/-! Continuity, adaptedness and projection of the recovered frame. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Immersion

open FlagAreas.Normal FlagAreas.Construction
open scoped ENNReal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 k}
    {Y : ℝ → Γ → FullFlag n} {V' : ℝ → Γ → Frame n}
    {s t : ℝ} {A : Set Ω} {B : Set Γ} {w : Ω → ℝ≥0∞}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open PathArea Symmetry

variable {a : Selection n}

def recovered (a : Selection n) (r : Fin n) (X : ℝ → Ω → FullFlag n) (t : ℝ) :=
  lift a r t ∘ Affine.flags X

omit m in
theorem recovered_eq (a : Selection n) (r : Fin n) (X : ℝ → Ω → FullFlag n)
    (ht : 0 ≤ t) (x : Ω) :
    recovered a r X t x = Affine.lift r X t x * phase (area a r t (Affine.flags X x)) := by
  simp only [recovered,Function.comp_apply,lift,Affine.flags,Real.coe_toNNReal _ ht,
    Affine.lift,max_eq_left ht]
  rfl

omit [IsProbabilityMeasure P] in
theorem recovered_spec (h : FlagDiffusion P ℱ r X) (a : Selection n) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → InChart (recovered a r X t x) r ∧
      projection (recovered a r X) t x = X t x ∧
      (↑(recovered a r X t x) : Mat n) =
        SkewProduct.liftMatrix ((X t x).chart r) (area a r t (Affine.flags X x)) := by
  filter_upwards [h.interior,Affine.lift_spec h] with x hx hs t ht
  have E := recovered_eq a r X ht x
  refine ⟨?_,?_,?_⟩
  · intro j
    rw [E,phase,rotate_entry]
    exact mul_ne_zero ((hs t ht).1 j) (Circle.coe_ne_zero _)
  · rw [projection,E,phase,flag_phase]
    exact (hs t ht).2.1
  rw [E]
  unfold Affine.lift
  rw [max_eq_left ht]
  exact (frame_spec (hx t ht)).2.2.2 _

omit [IsProbabilityMeasure P] in
theorem recovered_cont (p : Diffusion P ℱ X) (h : FlagDiffusion P ℱ r X)
    (ha : Realizes (P.map (Affine.flags X)) r a) :
    ContinuousFrame P ℱ (recovered a r X) := by
  have hc : ∀ᵐ x ∂P, Continuous (fun t => area a r t (Affine.flags X x)) :=
    (ae_of_ae_map p.meas.aemeasurable ha.regular).mono fun _ hx => area_continuous a r hx
  constructor
  · intro t i j
    exact (continuous_subtypeVal.matrix_elem i j).measurable.comp ((lift_past a r).adapted p t)
  · intro t ht i j
    have H : Measurable (lift a r t) :=
      ((frame_meas r).comp (measurable_pi_apply t.toNNReal)).mul
        ((phase_cont n).measurable.comp (area_meas a r t))
    exact (continuous_subtypeVal.matrix_elem i j).measurable.comp (H.comp p.meas)
  filter_upwards [(Affine.lift_cont h).paths,hc] with x hx hy
  exact (hx.mul ((phase_cont n).comp hy).continuousOn).congr fun t ht =>
    recovered_eq _ _ _ ht _

theorem lift_test {f : Frame n → ℂ} (hf : Continuous f) (a : Selection n) (r : Fin n) :
    Past (fun t z => f (lift a r t z)) :=
  ⟨fun t => hf.measurable.comp ((lift_past a r).1 t),
    fun t v w he => congrArg f ((lift_past a r).2 t v w he)⟩

omit [IsProbabilityMeasure P] in
theorem lift_reads (p : ContinuousFrame P ℱ U)
    (he : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → recovered a r X t x = U t x)
    (f : Frame n → ℂ) {g : Frame n → ℂ} (hg : Continuous g) :
    Reads P X (fun t z => f (lift a r t z)) (fun t z => g (lift a r t z))
      (fun t x => f (U t x)) (fun t x => g (U t x)) := by
  filter_upwards [p.paths,he] with x hx h
  exact ⟨hg.comp_continuousOn hx,fun t ht =>
    ⟨congrArg f (h t ht),congrArg g (h t ht)⟩⟩

theorem recovered_problem [NeZero n] (p : Diffusion P ℱ X) (h : FlagDiffusion P ℱ r X)
    (q : ContinuousFrame Q 𝒢 V') (hq : MatrixProblem horizontalDir Q 𝒢 V')
    (hi : P.map (X 0) = Q.map (projection V' 0))
    (ha : Realizes (Q.map (flagPath V')) r a)
    (he : ∀ᵐ y ∂Q, ∀ t, 0 ≤ t → recovered a r (projection V') t y = V' t y) :
    ContinuousFrame P ℱ (recovered a r X) ∧ MatrixProblem horizontalDir P ℱ (recovered a r X) := by
  have d := Normal.project q hq (.inr rfl)
  have hc : Realizes (P.map (Affine.flags X)) r a := by
    rw [p.law d hi]
    exact ha
  have c := recovered_cont p h hc
  refine ⟨c,?_⟩
  intro F hf
  let f (V : Frame n) := F V
  have cf : Continuous f := hf.continuous.comp continuous_subtypeVal
  have cg := matrixOperator_continuous horizontalDir hf
  exact transfer p d hi (lift_test cf a r) (lift_test cg a r)
    (lift_reads c (.of_forall fun _ _ _ => rfl) f cg)
    (lift_reads q he f cg) (hq F hf) (q.bounded _ hf)

end FlagAreas.Immersion
