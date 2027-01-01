module

public import FlagAreas.Clock.StrongLaw
public import FlagAreas.Clock.Inverse

/-! A continuous Brownian driver and its exponential clock. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {a r s t : ℝ}

structure Driver (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) : Prop where
  brownian : IsBrownianReal B P
  obs : ∀ t, Measurable (B t)
  cont : ∀ ω, Continuous (fun t => B t ω)
  start : ∀ ω, B 0 ω = 0
  limit : ∀ ω, Tendsto (fun s : ℝ => B s.toNNReal ω / s) atTop (𝓝 0)

theorem driver_exists : ∃ B, Driver wiener B := by
  obtain ⟨B,h,hm,hc⟩ := brownian_exists
  obtain ⟨S,hS,hmS,h₀⟩ := exists_measurable_superset_of_null
    (ae_iff.mp ((strong_law h hm).and h.eval_zero_ae_eq_zero))
  let C (t : ℝ≥0) := Sᶜ.indicator (B t)
  have he (t : ℝ≥0) : B t =ᵐ[wiener] C t := by
    filter_upwards [show ∀ᵐ ω ∂wiener, ω ∉ S by simpa [ae_iff] using h₀] with ω hw
    simp [C,hw]
  have hg (ω : Noise) (hw : ω ∉ S) : Tendsto (fun s : ℝ => B s.toNNReal ω / s) atTop (𝓝 0) ∧
      B 0 ω = 0 := of_not_not fun h => hw (hS h)
  have hC (ω) : Continuous (fun t => C t ω) := by
    by_cases hw : ω ∈ S
    · simp [C,hw]; exact continuous_const
    simpa [C,hw] using hc ω
  refine ⟨C,⟨h.toIsPreBrownianReal.congr he,.of_forall hC⟩,fun t =>
    (hm t).indicator hmS.compl,hC,?_,?_⟩
  · intro ω
    by_cases hw : ω ∈ S
    · simp [C,hw]
    simpa [C,hw] using (hg ω hw).2
  intro ω
  by_cases hw : ω ∈ S
  · simp [C,hw]
  simpa [C,hw] using (hg ω hw).1

def height (B : ℝ≥0 → Ω → ℝ) (r a : ℝ) (ω : Ω) (s : ℝ) :=
  2 * (log r + B s.toNNReal ω + a*s)

def radius (B : ℝ≥0 → Ω → ℝ) (r a s : ℝ) (ω : Ω) :=
  exp (log r + B s.toNNReal ω + a*s)

def time (B : ℝ≥0 → Ω → ℝ) (r a s : ℝ) (ω : Ω) :=
  elapsed (height B r a ω) s

def clock (B : ℝ≥0 → Ω → ℝ) (r a t : ℝ) (ω : Ω) :=
  inverse (height B r a ω) t

omit m in
theorem radius_sq (B : ℝ≥0 → Ω → ℝ) (r a s : ℝ) (ω : Ω) :
    radius B r a s ω ^ 2 = exp (height B r a ω s) := by
  rw [radius,height,sq,← exp_add,two_mul]

namespace Driver

variable (h : Driver P B)
include h

theorem regular (ha : 0 < a) (r : ℝ) (ω : Ω) : Regular (height B r a ω) (2*a) := by
  have hc : Continuous (fun s : ℝ => B s.toNNReal ω) := (h.cont ω).comp (show Continuous Real.toNNReal by fun_prop)
  refine ⟨continuous_const.mul ((continuous_const.add hc).add (continuous_const.mul continuous_id)),by positivity,?_⟩
  have H : Tendsto (fun s => 2 * (log r / s + B s.toNNReal ω / s + a)) atTop
      (𝓝 (2*(0+0+a))) :=
    (((tendsto_const_nhds.div_atTop tendsto_id).add (h.limit ω)).add_const a).const_mul 2
  rw [zero_add,zero_add] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  unfold height
  field_simp

theorem clock_limit (ha : 0 < a) (r : ℝ) (ω : Ω) :
    Tendsto (fun t => clock B r a t ω / log t) atTop (𝓝 (2*a)⁻¹) :=
  (h.regular ha r ω).asymptotic

end Driver

end FlagAreas.Clock
