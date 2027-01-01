module

public import FlagAreas.Bridge.Convolution

/-! The Fourier transform of the lifted transition density. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Bridge

variable {n : ℕ} {u x y : Coord n} {r b t s : ℝ}

open Inversion

def lift (b t : ℝ) (x y : Coord n) (v : State n) := joint 0 x y 0 t * pdf b t x y v

def fourier (b t : ℝ) (x y : Coord n) (v : State n) : ℂ :=
  ↑(joint v x y (rate v + Berger.correction b v) t)

theorem lift_symm (b t : ℝ) (x y : Coord n) (v : State n) :
    lift b t y x (-v) = lift b t x y v := by
  rw [lift,lift,pdf_even,pdf_symm,joint_symm]

theorem fourier_eq (hn : 2 ≤ n) (hx : inside x) (hy : inside y) (ht : 0 < t)
    (b : ℝ) (v : State n) :
    fourier b t x y v = ↑(joint 0 x y 0 t) * phi b t x y v := by
  rw [fourier,phi,ratio,← Complex.ofReal_mul,mul_div_cancel₀ _ (joint_pos hn _ hx hy _ ht).ne']

theorem fourier_bound (hn : 2 ≤ n) (hx : inside x) (hy : inside y) (ht : 0 < t)
    (b : ℝ) (v : State n) :
    ‖fourier b t x y v‖ ≤ joint 0 x y 0 t * Winding.envelope b t v := by
  rw [fourier_eq hn hx hy ht,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (joint_pos hn _ hx hy _ ht).le]
  exact mul_le_mul_of_nonneg_left (phi_bound hn hx hy ht b _) (joint_pos hn _ hx hy _ ht).le

theorem fourier_meas {α : Type*} [MeasurableSpace α] {X Y : α → Coord n} {V : α → State n}
    (hn : 0 < n) (b t : ℝ) (hx : Measurable X) (hy : Measurable Y) (hv : Measurable V) :
    Measurable (fun z => fourier b t (X z) (Y z) (V z)) := by
  let U (z : α) : Coord n := V z
  have hu : Measurable U := (coords_cont n).measurable.comp hv
  have hq : Measurable (fun z => transition (U z) (X z) (Y z) t) := by
    refine Measurable.tsum fun i => ?_
    have hc : Continuous (fun p : Coord n × Coord n × Coord n =>
        Spectral.term p.1 p.2.1 p.2.2 i t) :=
      term_cont hn continuous_fst (by fun_prop) (by fun_prop) continuous_const i
    exact hc.measurable.comp (hu.prodMk (hx.prodMk hy))
  have hc : Measurable (fun z => normConst (params (U z))) :=
    (base_cont hn continuous_id).measurable.comp hu
  have hr : Measurable (fun z => rate (U z)) := (rate_cont n).measurable.comp hu
  change Measurable (fun z => (↑(joint (U z) (X z) (Y z)
    (rate (U z) + Berger.correction b (U z)) t) : ℂ))
  unfold joint radialWeight Berger.correction
  fun_prop

theorem inverse_scalar (c : ℝ) (f : State n → ℂ) (v : State n) :
    inverse (fun w => ↑c * f w) v = c * inverse f v := by
  unfold inverse
  simp_rw [mul_left_comm _ (c : ℂ),integral_const_mul,Complex.re_ofReal_mul]

theorem lifted_inverse (hn : 2 ≤ n) (hx : inside x) (hy : inside y) (ht : 0 < t)
    (b : ℝ) (v : State n) : lift b t x y v = inverse (fourier b t x y) v := by
  rw [show fourier b t x y = _ from funext (fourier_eq hn hx hy ht b),inverse_scalar]
  rfl

theorem lift_angular (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hs : 0 < s)
    (hx : inside x) (hy : inside y) {z : Coord n} (hz : inside z) (v : State n) :
    ∫ w, lift b t x z w * lift b s z y (v-w) =
      inverse (fun u => fourier b t x z u * fourier b s z y u) v := by
  have he (u : State n) : fourier b t x z u * fourier b s z y u =
      ↑(joint 0 x z 0 t * joint 0 z y 0 s) * (phi b t x z u * phi b s z y u) := by
    rw [fourier_eq hn hx hz ht,fourier_eq hn hz hy hs,Complex.ofReal_mul]
    ring
  simp_rw [he,inverse_scalar,← angular hn hb ht hs hx hy hz,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun w => by simp only [lift];ring)

end FlagAreas.Bridge
