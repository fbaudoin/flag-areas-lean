module

public import FlagAreas.Lamperti.Path

/-! The inverse-square clock and the no-zero event on continuous path space. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Clock
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Lamperti

open FlagAreas.Euclidean
open scoped ComplexConjugate

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}
    {r t s a : ℝ} {z : Row n} {G : Ω → Pinned.Path n}

open Uniqueness (slice slice_pi generate)

namespace Brownian

variable {Z : ℝ → Ω → Row n} {W : ℝ → Γ → Row n} {A : Set Ω} {D : Set Γ}

def inverseSquare (Z : ℝ → Ω → Row n) (t : ℝ) (w : Ω) :=
  ∫ u in (0:ℝ)..t, (square (Z u w))⁻¹

def onPath (u : ℝ) (γ : Path n) := γ u.toNNReal

def duration (t : ℝ) := inverseSquare (onPath (n := n)) t

theorem duration_meas (t : ℝ) : Measurable (duration (n := n) t) := by
  have hc : Continuous (fun p : ℝ × Path n => (square (p.2 p.1.toNNReal))) := by
    unfold square
    fun_prop
  unfold duration inverseSquare onPath
  simp only [intervalIntegral]
  exact hc.measurable.inv.stronglyMeasurable.integral_prod_left'.measurable.sub
    hc.measurable.inv.stronglyMeasurable.integral_prod_left'.measurable

theorem Version.duration_eq {F : Ω → Path n} (p : Version P Z F) :
    ∀ᵐ w ∂P, ∀ t, 0 ≤ t → duration t (F w) = inverseSquare Z t w := by
  filter_upwards [p.eq] with w hw t ht
  unfold duration inverseSquare
  rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  simp only [onPath,hw,Real.coe_toNNReal _ hu.1.le]

theorem duration_cont (hn : 2 ≤ n) {γ : Path n} (h : safe γ) : Continuous (fun t => duration t γ) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hp (s : ℝ) : 0 < square (onPath s γ) :=
    Finset.sum_pos (fun i _ => pow_pos (norm_pos_iff.mpr (h _ i)) _) Finset.univ_nonempty
  have hc : Continuous (fun s => (square (onPath s γ))⁻¹) :=
    (show Continuous (fun s => square (onPath s γ)) by unfold onPath square;fun_prop).inv₀
      (fun s => (hp s).ne')
  exact continuous_iff_continuousAt.mpr fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (0:ℝ) t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).continuousAt

theorem rational_limit {f : ℝ → ℝ} {a : ℝ} (hc : ∀ t, 1 < t → ContinuousAt f t)
    (h : Tendsto (fun q : ℚ => f q) atTop (𝓝 a)) : Tendsto f atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨q,hq⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h (ε/2) (by positivity))
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop (q:ℝ)] with x hx hqx
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp (hc x hx) (ε/2) (by positivity)
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show x < x+δ by linarith)
  have he : dist (r:ℝ) x < δ := by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hr)];linarith
  have hl := hδ he
  have H := hq r (Rat.cast_le (K := ℝ) |>.mp (hqx.trans hr.le))
  exact (dist_triangle_left _ _ _).trans_lt ((add_lt_add hl H).trans_eq (add_halves ε))

def typical (γ : Path n) := safe γ ∧
  Tendsto (fun q : ℚ => duration q γ / log q) atTop (𝓝 (2*Euclidean.speed n)⁻¹)

theorem typical_meas : MeasurableSet {γ : Path n | typical γ} := by
  exact safe_meas.inter (measurableSet_tendsto _ (f := fun q : ℚ => fun γ : Path n =>
    duration q γ / log q) (fun q => (duration_meas _).div_const _))

theorem typical.limit (hn : 2 ≤ n) {γ : Path n} (h : typical γ) :
    Tendsto (fun t => duration t γ / log t) atTop (𝓝 (2*Euclidean.speed n)⁻¹) := by
  refine rational_limit (fun t ht => ?_) h.2
  exact (duration_cont hn h.1).continuousAt.div (Real.continuousAt_log (by linarith))
    (Real.log_pos ht).ne'

end Brownian

end FlagAreas.Lamperti
