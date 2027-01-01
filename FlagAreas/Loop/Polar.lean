module

public import FlagAreas.Loop.Cells

/-! Express the near-return event using only the sphere endpoint. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Loop

open FlagAreas.Period ProbabilityTheory

variable {n : ℕ} {x y v : Coord n} {b t ε : ℝ}

open Geometry

def step (z w : Row n) : Coord n := fun i => (2*π)⁻¹ * Complex.arg (w i / z i)

def returns (z : Row n) (ε : ℝ) :=
  {w : Row n | masses w ∈ Metric.ball (masses z) ε ∧ step z w ∈ Metric.ball 0 ε}

theorem arg_ratio {z w : ℂ} {a : ℝ} (hz : z ≠ 0) (hw : w ≠ 0)
    (he : (‖w‖ : ℂ) * Complex.exp (↑(Complex.arg z + a) * Complex.I) = w) :
    Complex.arg (w/z) = toIocMod two_pi_pos (-π) a := by
  have H : w/z = (↑(‖w‖ / ‖z‖) : ℂ) * Complex.exp (a * Complex.I) := by
    rw [div_eq_iff hz]
    conv_rhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [Complex.ofReal_div]
    refine he.symm.trans ?_
    rw [Complex.ofReal_add,add_mul,Complex.exp_add]
    have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    field_simp
  rw [H,Complex.arg_ofReal_mul (div_pos (norm_pos_iff.mpr hw) (norm_pos_iff.mpr hz)),
    Complex.arg_exp_mul_I]

theorem step_eq {z w : Row n} {a : State n} (hz : ∀ i, z i ≠ 0)
    (he : ∀ i, w i ≠ 0 ∧ (‖w i‖ : ℂ) *
      Complex.exp (↑(Complex.arg (z i) + a i) * Complex.I) = w i) :
    step z w = revolutions a - grid (index (revolutions a)) := by
  let k := index (revolutions a)
  ext i
  have H := (mem_cell k (revolutions a)).mpr rfl i
  change (2*π)⁻¹ * Complex.arg (w i / z i) = (2*π)⁻¹ * a i - (k i : ℝ)
  change (2*π)⁻¹ * a i - (k i : ℝ) ∈ Ioc (-(1/2)) (-(1/2)+1) at H
  have hp := two_pi_pos
  rw [arg_ratio (hz i) (he i).1 (he i).2,← toIocMod_sub_zsmul _ _ _ (k i),
    zsmul_eq_mul, (toIocMod_eq_self _).mpr]
  · field_simp
  constructor
  · have h := mul_lt_mul_of_pos_left H.1 hp
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hp.ne'] at h
    linarith
  · have h := mul_le_mul_of_nonneg_left H.2 hp.le
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hp.ne'] at h
    linarith

theorem mem_all (hε : ε ≤ 1/2) (v : Coord n) :
    v ∈ allSlabs n ε ↔ v - grid (index v) ∈ Metric.ball 0 ε := by
  simp only [allSlabs,mem_iUnion,Metric.mem_ball,dist_zero_right]
  constructor
  · rintro ⟨k,hk⟩
    rw [index_eq hε k hk,← dist_eq_norm]
    exact hk
  · intro h
    exact ⟨index v,by simpa [slab,dist_eq_norm] using h⟩

theorem step_meas (z : Row n) : Measurable (step z) :=
  Measurable.of_eval fun i => measurable_const.mul
    (show Measurable (fun w : Row n => w i / z i) by fun_prop).carg

theorem returns_meas (z : Row n) (ε : ℝ) : MeasurableSet (returns z ε) :=
  ((show Continuous (masses (n := n)) by unfold masses;fun_prop).measurable measurableSet_ball).inter
    (step_meas z measurableSet_ball)

theorem step_self {z : Row n} (hz : ∀ i, z i ≠ 0) : step z z = 0 := by
  ext i
  simp [step,div_self (hz i)]

theorem returns_mem {z : Row n} (hz : ∀ i, z i ≠ 0) (hε : 0 < ε) : returns z ε ∈ 𝓝 z := by
  have hc : ContinuousAt (step z) z := by
    refine continuousAt_pi.mpr fun i => continuousAt_const.mul ?_
    have h : z i / z i ∈ Complex.slitPlane := by simp [div_self (hz i)]
    exact (Complex.continuousAt_arg h).comp (f := fun w : Row n => w i / z i) ((continuous_apply i).continuousAt.div_const _)
  have hc' : Continuous (masses (n := n)) := by unfold masses;fun_prop
  have hr : masses ⁻¹' Metric.ball (masses z) ε ∈ 𝓝 z := (hc'.tendsto z) (Metric.ball_mem_nhds _ hε)
  have ha : step z ⁻¹' Metric.ball 0 ε ∈ 𝓝 z := hc (by rw [step_self hz]; exact Metric.ball_mem_nhds _ hε)
  exact inter_mem hr ha

def restore (z : Row n) (p : Coord n × Coord n) : Row n := fun i =>
  (↑(√(p.1 i) / ‖z i‖) : ℂ) * Complex.exp (↑(2*π*p.2 i) * Complex.I) * z i

theorem restore_cont (z : Row n) : Continuous (restore z) := by
  unfold restore
  fun_prop

theorem restore_step {z : Row n} (hz : ∀ i, z i ≠ 0) (w : Row n) :
    restore z (masses w,step z w) = w := by
  ext i : 1
  simp only [restore,masses,Real.sqrt_sq (norm_nonneg _),step,← mul_assoc,
    mul_inv_cancel₀ two_pi_pos.ne',one_mul]
  rw [← norm_div,Complex.norm_mul_exp_arg_mul_I,div_mul_cancel₀ _ (hz i)]

theorem returns_basis {z : Row n} (hz : ∀ i, z i ≠ 0) :
    (𝓝 z).HasBasis (fun ε : ℝ => 0 < ε) (returns z) := by
  refine ⟨fun s => ⟨fun hs => ?_,fun ⟨_,hε,h⟩ => mem_of_superset (returns_mem hz hε) h⟩⟩
  have h := (restore_cont z).tendsto (masses z,step z z)
  rw [restore_step hz,step_self hz] at h
  obtain ⟨δ,hδ,H⟩ := Metric.mem_nhds_iff.mp (h hs)
  refine ⟨δ,hδ,fun w hw => ?_⟩
  have hg : (masses w,step z w) ∈ Metric.ball (masses z,0) δ := by
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hw.1) (Metric.mem_ball.mp hw.2)
  have he : restore z (masses w,step z w) ∈ s := H hg
  rwa [restore_step hz] at he

end FlagAreas.Loop
