module

public import FlagAreas.Period.Angular

/-! Composition of the torus Fourier coefficients in the radial coordinate. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Period

variable {n : ℕ} {x y z : Coord n} {b t s : ℝ}

variable {μ : Measure (Coord n)}

theorem coefficient_eq (hn : 2 ≤ n) (ht : 0 < t) (hx : inside x) (hy : inside y)
    (b : ℝ) (k : WindingIndex n) :
    coefficient b t x y k = ↑(normConst (params (0 : Coord n))) * fourier b t x y (frequency k) := by
  rw [coefficient,fourier_eq hn hx hy ht,joint_zero,← mul_assoc,← Complex.ofReal_mul,
    mul_div_cancel₀ _ (base_pos 0 (show 0 < n by omega)).ne']

theorem coefficient_comp (ref : Reference μ) (hn : 2 ≤ n) (ht : 0 < t) (hs : 0 < s)
    (hx : inside x) (hy : inside y) (b : ℝ) (k : WindingIndex n) :
    ∫ z, coefficient b t x z k * coefficient b s z y k ∂law 0 μ = coefficient b (t+s) x y k := by
  let c := normConst (params (0 : Coord n))
  let v : Coord n := frequency k
  let r := rate v + Berger.correction b v
  have hn' : 0 < n := by omega
  calc
    _ = ∫ z, (↑(c^2 * (joint v x z r t * joint v z y r s)) : ℂ) ∂law 0 μ := by
      apply integral_congr_ae
      filter_upwards [ref.law_inside 0] with z hz
      rw [coefficient_eq hn ht hx hz,coefficient_eq hn hs hz hy]
      simp only [Bridge.fourier,c,v,r,Complex.ofReal_mul,Complex.ofReal_pow]
      ring
    _ = _ := by
      rw [integral_complex_ofReal,law_zero ref hn',integral_const_mul,
        joint_semigroup ref hn _ hx.simplex hy.simplex _ ht hs,
        coefficient_eq hn (add_pos ht hs) hx hy,Bridge.fourier,← Complex.ofReal_mul]
      have h := base_pos (0 : Coord n) hn'
      unfold c r v
      field_simp

theorem phi_meas {α : Type*} [MeasurableSpace α] {X Y : α → Coord n} {V : α → State n}
    (hn : 0 < n) (b t : ℝ) (hx : Measurable X) (hy : Measurable Y) (hv : Measurable V) :
    Measurable (fun z => phi b t (X z) (Y z) (V z)) := by
  have h := (trans_meas hn (0 : Coord n) t).comp (hx.prodMk hy)
  simp_rw [phi,Bridge.ratio,joint_zero,Complex.ofReal_div]
  exact (fourier_meas hn b t hx hy hv).div (h.complex_ofReal.div_const _)

theorem coeff_meas {α : Type*} [MeasurableSpace α] {X Y : α → Coord n}
    (hn : 0 < n) (b t : ℝ) (hx : Measurable X) (hy : Measurable Y) (k : WindingIndex n) :
    Measurable (fun z => coefficient b t (X z) (Y z) k) :=
  ((trans_meas hn (0 : Coord n) t).comp (hx.prodMk hy)).complex_ofReal.mul
    (phi_meas hn b t hx hy measurable_const)

theorem turns_meas {α : Type*} [MeasurableSpace α] {X Y V : α → Coord n}
    (hn : 0 < n) (b t : ℝ) (hx : Measurable X) (hy : Measurable Y) (hv : Measurable V) :
    Measurable (fun z => turns b t (X z) (Y z) (V z)) := by
  have h := (trans_meas hn (0 : Coord n) t).comp (hx.prodMk hy)
  refine (measurable_const.mul h).mul ?_
  unfold Bridge.pdf Inversion.inverse
  apply Complex.measurable_re.comp
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right' (f := fun p : α × State n => Inversion.wave (radians (V p.1)) p.2 * phi b t (X p.1) (Y p.1) (Inversion.scale p.2))
  refine Measurable.stronglyMeasurable (Measurable.mul ?_ ?_)
  · unfold Inversion.wave radians
    fun_prop
  · exact phi_meas hn b t (hx.comp measurable_fst) (hy.comp measurable_fst)
      (by unfold Inversion.scale;fun_prop)

theorem coefficient_bound (hn : 2 ≤ n) (ht : 0 < t) (hx : inside x) (hy : inside y)
    (b : ℝ) (k : WindingIndex n) :
    ‖coefficient b t x y k‖ ≤ transition 0 x y t * Winding.envelope b t (frequency k) := by
  rw [coefficient,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (transition_pos hn _ hx.simplex hy.simplex ht).le]
  exact mul_le_mul_of_nonneg_left (phi_bound hn hx hy ht b _)
    (transition_pos hn _ hx.simplex hy.simplex ht).le

end FlagAreas.Period
