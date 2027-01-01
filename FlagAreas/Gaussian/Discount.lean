module

public import FlagAreas.Gaussian.Integration

/-! Exponential damping by a nonnegative adapted potential. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t T C : ℝ} {F G M D R : ℝ → Ω → ℂ}
    {A : Set Ω}

variable {V : ℝ → Ω → ℝ}

def discount (V : ℝ → Ω → ℝ) (t : ℝ) (x : Ω) : ℂ :=
  ↑(Real.exp (version 0 (fun u y => (V u y : ℂ)) t x).re)

def speed (V : ℝ → Ω → ℝ) (t : ℝ) (x : Ω) : ℂ :=
  -↑(V t x) * discount V t x

theorem discount_meas (h : Observed ℱ V) : Observed ℱ (discount V) := by
  intro t ht
  have H := version_meas (F := 0) (G := fun u y => (V u y : ℂ))
    (ℱ := ℱ) (fun _ _ => measurable_const)
    (fun u hu => Complex.measurable_ofReal.comp (h u hu)) t.toNNReal
  rw [Real.coe_toNNReal _ ht] at H
  exact Complex.measurable_ofReal.comp (Real.measurable_exp.comp
    (Complex.measurable_re.comp H.measurable))

omit m in
theorem discount_eq {x : Ω} (h : ContinuousOn (fun u => V u x) (Ici 0)) (ht : 0 ≤ t) :
    discount V t x = ↑(Real.exp (-(∫ u in (0:ℝ)..t, V u x))) := by
  have hc : ContinuousOn (fun u => (V u x : ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn h
  rw [discount,version_eq (G := fun u y => (V u y : ℂ)) hc ht,compensated,integral_eq (G := fun u y => (V u y : ℂ)) hc ht,intervalIntegral.integral_ofReal]
  simp

def attenuation (V : ℝ → Ω → ℝ) (x : Ω) (t : ℝ) :=
  Real.exp (-(∫ u in (0:ℝ)..t, V (max u 0) x))

omit m in
theorem discount_att {x : Ω} (h : ContinuousOn (fun u => V u x) (Ici 0)) (ht : 0 ≤ t) :
    discount V t x = ↑(attenuation V x t) := by
  rw [discount_eq h ht,attenuation]
  congr 3
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  rw [max_eq_left (show 0 ≤ u from cut le_rfl ht hu)]

omit m in
theorem att_deriv {x : Ω} (h : ContinuousOn (fun u => V u x) (Ici 0)) (t : ℝ) :
    HasDerivAt (attenuation V x) (-(V (max t 0) x) * attenuation V x t) t := by
  have hc : Continuous (fun r : ℝ => V (max r 0) x) :=
    h.comp_continuous (by fun_prop) (fun _ => le_max_right _ _)
  have H := intervalIntegral.integral_hasDerivAt_right (a := 0)
    (hc.intervalIntegrable _ t) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [mul_comm]
  exact H.neg.exp

omit m in
theorem att_bound {x : Ω} (h : ∀ t, 0 ≤ t → 0 ≤ V t x) (ht : 0 ≤ t) :
    attenuation V x t ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (intervalIntegral.integral_nonneg ht fun u _ => h _ (le_max_right u 0)))


theorem discount_weight (h : Observed ℱ V) (hp : ∀ᵐ x ∂P,
    ContinuousOn (fun u => V u x) (Ici 0) ∧ ∀ u, 0 ≤ u → 0 ≤ V u x) :
    Weight P ℱ (discount V) (speed V) := by
  refine ⟨discount_meas h,fun u hu => ((Complex.measurable_ofReal.comp
    (h u hu)).neg).mul (discount_meas h u hu),?_⟩
  filter_upwards [hp] with x hx
  have hc : Continuous (attenuation V x) :=
    continuous_iff_continuousAt.mpr fun t => (att_deriv hx.1 t).continuousAt
  have hd : ContinuousOn (fun u => discount V u x) (Ici 0) :=
    (Complex.continuous_ofReal.comp hc).continuousOn.congr fun u hu => discount_att hx.1 hu
  have hr : ContinuousOn (fun u => speed V u x) (Ici 0) :=
    (Complex.continuous_ofReal.comp_continuousOn hx.1).neg.mul hd
  refine ⟨hd,hr,?_,?_,?_⟩
  · intro u hu
    have H := (att_deriv hx.1 u).ofReal_comp
    rw [max_eq_left hu.le,Complex.ofReal_mul,Complex.ofReal_neg] at H
    rw [speed,discount_att hx.1 hu.le]
    exact H.congr_of_eventuallyEq ((eventually_ge_nhds hu).mono fun _ ht => discount_att hx.1 ht)
  · intro u hu
    rw [discount_att hx.1 hu,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (show 0 < attenuation V x u from Real.exp_pos _)]
    exact att_bound hx.2 hu
  · intro a b ha hab
    have H : (∫ u in a..b, ‖speed V u x‖) = -attenuation V x b - -attenuation V x a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -attenuation V x u)
        (fun u hu => ?_) (hr.norm.mono (cut ha hab)).intervalIntegrable
      have h0 : 0 ≤ u := cut ha hab hu
      have e := (att_deriv hx.1 u).neg
      rw [max_eq_left h0,neg_mul,neg_neg] at e
      rw [speed,norm_mul,norm_neg,discount_att hx.1 h0,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (hx.2 u h0),Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (show 0 < attenuation V x u from Real.exp_pos _)]
      exact e
    rw [H]
    linarith [att_bound hx.2 ha,show 0 < attenuation V x b from Real.exp_pos _]

end FlagAreas.Gaussian
