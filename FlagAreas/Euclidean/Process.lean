module

public import FlagAreas.Pinned.Path
public import FlagAreas.Clock.Transfer

/-! Skew product built from a round sphere diffusion and an independent driver. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Clock
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Euclidean

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}
    {r t s : ℝ} {z : Row n} {G : Ω → Pinned.Path n}

def speed (n : ℕ) := (n:ℝ)-1

theorem speed_pos (hn : 2 ≤ n) : 0 < speed n := by
  unfold speed
  exact sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))

def τ (n : ℕ) (B : ℝ≥0 → Γ → ℝ) (r t : ℝ) (y : Γ) :=
  clock B r (speed n) (max t 0) y

def radial (n : ℕ) (B : ℝ≥0 → Γ → ℝ) (r t : ℝ) (y : Γ) :=
  radius B r (speed n) (τ n B r t y) y

def process (B : ℝ≥0 → Γ → ℝ) (r : ℝ) (G : Ω → Pinned.Path n) (t : ℝ) (p : Ω × Γ) :=
  radial n B r t p.2 • (G p.1 (τ n B r t p.2)).1

def angle (G : Ω → Pinned.Path n) (t : ℝ) (x : Ω) := (G x t).2

def ζ (B : ℝ≥0 → Γ → ℝ) (r : ℝ) (G : Ω → Pinned.Path n) (t : ℝ) (p : Ω × Γ) :=
  angle G (τ n B r t p.2) p.1

section

variable (hn : 2 ≤ n) (h : Driver Q B)
include hn h

theorem τ_meas (r t : ℝ) : Measurable (τ n B r t) :=
  h.clock_meas r (speed_pos hn) (le_max_right t 0)

theorem τ_cont (r : ℝ) (y : Γ) : Continuous (fun t => τ n B r t y) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact ((h.regular (speed_pos hn) r y).contAt (le_max_right t 0)).comp (f := fun u : ℝ => max u 0)
    (continuous_id.max continuous_const).continuousAt

theorem τ_limit (r : ℝ) (y : Γ) : Tendsto (fun t => τ n B r t y) atTop atTop := by
  refine (h.regular (speed_pos hn) r y).diverge.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp [τ,ht,clock]

theorem τ_rate (r : ℝ) (y : Γ) :
    Tendsto (fun t => 2 * τ n B r t y / log t) atTop (𝓝 (speed n)⁻¹) := by
  have H := (h.clock_limit (speed_pos hn) r y).const_mul 2
  rw [show 2 * (2 * speed n)⁻¹ = (speed n)⁻¹ by ring] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp [τ,ht,mul_div_assoc]

theorem radial_meas (r t : ℝ) : Measurable (radial n B r t) := by
  have hm : Measurable (Function.uncurry (radius B r (speed n))) :=
    measurable_uncurry_of_continuous_of_measurable (h.radius_cont _ _) fun s =>
      continuous_exp.measurable.comp ((measurable_const.add (h.obs _)).add measurable_const)
  exact hm.comp ((τ_meas hn h _ _).prodMk measurable_id)

theorem process_meas (r : ℝ) (hg : Measurable G) (t : ℝ) : Measurable (process B r G t) := by
  have hc : Continuous (fun p : Pinned.Path n × ℝ => (p.1 p.2).1) := by fun_prop
  exact ((radial_meas hn h _ _).comp measurable_snd).smul (hc.measurable.comp
    ((hg.comp measurable_fst).prodMk ((τ_meas hn h _ _).comp measurable_snd)))

omit m in
theorem process_cont (r : ℝ) (G : Ω → Pinned.Path n) (p : Ω × Γ) :
    Continuous (fun t => process B r G t p) :=
  ((h.radius_cont _ _ _).comp (τ_cont hn h r p.2)).smul
    ((G p.1).continuous.fst.comp (τ_cont hn h r p.2))

end

theorem angle_meas (hg : Measurable G) : Measurable (Function.uncurry (angle G)) := by
  have hc : Continuous (fun p : Pinned.Path n × ℝ => (p.1 p.2).2) := by fun_prop
  exact hc.measurable.comp ((hg.comp measurable_snd).prodMk measurable_fst)

end FlagAreas.Euclidean
