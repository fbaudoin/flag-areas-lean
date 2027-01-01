module

public import FlagAreas.Winding.Sphere
public import FlagAreas.Inversion.Test

/-! Lebesgue density of the winding vector at a given radial endpoint. -/

open Filter Topology MeasureTheory Set FlagAreas.Endpoint FlagAreas.Dirichlet
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Winding

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Coord n} {Z : Ω → State n} {x y : Coord n} {t b ε : ℝ}
    {F : State n → Coord n → ℂ}

open ProbabilityTheory Inversion

def pdf (F : State n → Coord n → ℂ) (y : Coord n) :=
  Inversion.inverse (fun u => F u y)

theorem integrable_envelope (hb : b ≠ 0) (ht : 0 < t) :
    Integrable (fun u : State n => envelope b t (scale u)) := by
  let c := t * min 1 (b^2) * (2 * Real.pi)^2 / 2
  have hc : 0 < c := by unfold c; positivity
  have he (u : State n) : envelope b t (scale u) = Real.exp (-c * ‖u‖^2) := by
    have H (v : State n) : (∑ j, v j ^ 2) = ‖v‖^2 := by
      simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]
    rw [envelope,Berger.floorRate,H,scale,norm_smul,Real.norm_eq_abs,abs_neg,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    unfold c
    ring_nf
  simp_rw [he]
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hc]
  positivity

variable [IsProbabilityMeasure P]

theorem Estimate.integrable (p : Estimate P X Z F b t) (hb : b ≠ 0) (ht : 0 < t)
    (hy : inside y) : Integrable (fun u => F (scale u) y) := by
  have hm : Continuous (scale : State n → State n) := by unfold scale; fun_prop
  exact (integrable_envelope hb ht).mono'
    ((p.meas_freq hy).comp hm.measurable).aestronglyMeasurable
    (ae_of_all _ fun u => p.bound _ _ hy)

theorem Estimate.continuous (p : Estimate P X Z F b t) (hb : b ≠ 0) (ht : 0 < t) :
    ContinuousOn (fun z : Coord n × State n => pdf F z.1 z.2) {z | inside z.1} := by
  apply Complex.continuous_re.comp_continuousOn
  refine continuousOn_of_dominated (bound := fun u => envelope b t (scale u))
    (F := fun z : Coord n × State n => fun u => wave z.2 u * F (scale u) z.1)
    ?_ ?_ (integrable_envelope hb ht) ?_
  · intro z hz
    exact (show Continuous (wave z.2) by unfold wave; fun_prop).aestronglyMeasurable.mul
      (p.integrable hb ht hz).1
  · intro z hz
    filter_upwards with u
    rw [norm_mul,wave_norm,one_mul]
    exact p.bound _ _ hz
  · filter_upwards with u
    exact (show Continuous (fun z : Coord n × State n => wave z.2 u) by
      unfold wave; fun_prop).continuousOn.mul
        ((p.cont (scale u)).comp continuous_fst.continuousOn (fun _ hz => hz))

theorem Transform.char (p : Transform P X Z F) (u : State n) :
    ∀ᵐ x ∂P, charFun (condDistrib Z X P (X x)) u = F u (X x) := by
  let f (z : State n) := Complex.exp (↑(inner ℝ z u) * Complex.I)
  have he : f = fun z => phase u z := by
    funext z
    simp [f,phase,PiLp.inner_apply,mul_comm]
  have hi : Integrable (fun x => f (Z x)) P := by rw [he]; exact phase_int p.angle u
  have H := condExp_ae_eq_integral_condDistrib p.radial p.angle.aemeasurable
    (show Continuous f by unfold f; fun_prop).stronglyMeasurable hi
  have e := p.cond u
  change P[fun x => phase u (Z x) | given X] =ᵐ[P] _ at e
  have e' : P[fun x => f (Z x) | given X] =ᵐ[P] fun x => F u (X x) := by rw [he];exact e
  filter_upwards [H.symm.trans e'] with x hx
  rw [charFun_apply]
  exact hx


theorem Transform.char_ae (p : Transform P X Z F) :
    ∀ᵐ x ∂P, ∀ᵐ u : State n, charFun (condDistrib Z X P (X x)) (scale u) = F (scale u) (X x) := by
  let K : Kernel (State n × Ω) (State n) := (condDistrib Z X P).comap (fun z : State n × Ω => X z.2)
    (p.radial.comp measurable_snd)
  have hc : Measurable (fun z : State n × Ω => charFun (condDistrib Z X P (X z.2)) (scale z.1)) := by
    simp_rw [charFun_apply]
    have hm : Measurable (fun z : (State n × Ω) × State n =>
        Complex.exp (↑(inner ℝ z.2 (scale z.1.1)) * Complex.I)) := by
      unfold scale; fun_prop
    exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  have he : Measurable (fun z : State n × Ω => extend F (scale z.1,X z.2)) :=
    p.meas.comp ((show Measurable (fun z : State n × Ω => scale z.1) by
      unfold scale; fun_prop).prodMk (p.radial.comp measurable_snd))
  have H : ∀ᵐ u : State n, ∀ᵐ x ∂P, charFun (condDistrib Z X P (X x)) (scale u) =
      extend F (scale u,X x) := by
    filter_upwards with u
    filter_upwards [p.char (scale u),p.interior] with x hx hi
    rw [extend_eq_of_inside F _ hi,hx]
  filter_upwards [(Measure.ae_ae_comm (μ := (volume : Measure (State n))) (ν := P)
    (p := fun u x => charFun (condDistrib Z X P (X x)) (scale u) = extend F (scale u,X x)) (measurableSet_eq_fun hc he)).mp H,p.interior] with x hx hi
  filter_upwards [hx] with u hu
  exact hu.trans (extend_eq_of_inside F _ hi)

theorem Estimate.density (p : Estimate P X Z F b t) (hb : b ≠ 0) (ht : 0 < t) :
    ∀ᵐ x ∂P, condDistrib Z X P (X x) =
      volume.withDensity (fun z => ENNReal.ofReal (pdf F (X x) z)) ∧ ∀ z, 0 ≤ pdf F (X x) z := by
  filter_upwards [p.char_ae,p.interior] with x hx hi
  let μ := condDistrib Z X P (X x)
  have H : Integrable (fun u => charFun μ (scale u)) :=
    (p.integrable hb ht hi).congr (EventuallyEq.symm hx)
  have E : pdf F (X x) = Inversion.inverse (charFun μ) := by
    funext z
    unfold pdf Inversion.inverse
    exact congrArg Complex.re (integral_congr_ae (hx.mono fun u hu => congrArg (wave z u * ·) hu.symm))
  rw [E]
  exact ⟨Inversion.density H,Inversion.inverse_nonneg H⟩


omit [IsProbabilityMeasure P] in
theorem Transform.extend_nonneg (p : Transform P X Z F) {g : Coord n → ℝ}
    (hc : ContinuousOn g {a | inside a}) (hn : ∀ᵐ x ∂P, 0 ≤ g (X x))
    (hy : inside y) : 0 ≤ g y := by
  by_contra! h
  obtain ⟨ε,hε,he⟩ := Metric.continuousWithinAt_iff.mp (hc y hy)
    _ (neg_pos.mpr h)
  have hz : P (neighborhood X y ε) = 0 := by
    have H : ∀ᵐ x ∂P, x ∉ neighborhood X y ε := by
      filter_upwards [p.interior,hn] with x hx hd h'
      have hdist := he hx (show dist (X x) y < ε from h')
      rw [Real.dist_eq,abs_lt] at hdist
      linarith only [hd,hdist.2]
    simpa [ae_iff] using! H
  have hp := p.support y hy ε hε
  simp [measureReal_def,hz] at hp

theorem Estimate.nonneg (p : Estimate P X Z F b t) (hb : b ≠ 0) (ht : 0 < t)
    (hy : inside y) (z : State n) : 0 ≤ pdf F y z := by
  have hc := (p.continuous hb ht).comp (f := fun a : Coord n => (a,z))
    (s := {a | inside a}) (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hx => hx)
  exact p.extend_nonneg (g := fun a => pdf F a z) hc
    ((p.density hb ht).mono fun _ h => h.2 z) hy

theorem Estimate.density_meas (p : Estimate P X Z F b t) :
    Measurable (fun z : Coord n × State n =>
      {y | inside y}.indicator (fun y => pdf F y z.2) z.1) := by
  have H : Measurable (fun w : (Coord n × State n) × State n =>
      wave w.1.2 w.2 * extend F (scale w.2,w.1.1)) := by
    apply Measurable.mul
    · unfold wave; fun_prop
    · exact p.meas.comp (by unfold scale; fun_prop)
  have h := Complex.measurable_re.comp (H.stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable
  convert h using 1
  funext z
  by_cases hz : inside z.1
  · simp only [indicator_of_mem (show z.1 ∈ {y | inside y} from hz),Function.comp_apply,
      extend_eq_of_inside F _ hz]
    rfl
  · simp [extend,hz]

end FlagAreas.Winding
