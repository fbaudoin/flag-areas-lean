module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import FlagAreas.SquaresProblem

/-! A measurable continuous winding increment, starting at zero.
On every compact time interval a sufficiently fine mesh recovers
the increment exactly, independently of any logarithm branch. -/

open Filter Topology MeasureTheory Complex Set

@[expose] public noncomputable section

namespace FlagAreas.Geometry

def grid (t : ℝ) (N k : ℕ) : ℝ := k * (t / N)

theorem grid_mem {t : ℝ} (ht : 0 ≤ t) {N k : ℕ} (hk : k ≤ N) :
    grid t N k ∈ Icc 0 t := by
  refine ⟨by unfold grid; positivity, ?_⟩
  rcases Nat.eq_zero_or_pos N with h | h
  · simpa [grid, h] using ht
  · rw [grid, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (N : ℝ)), mul_comm t]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ht

theorem grid_dist {t : ℝ} (ht : 0 ≤ t) (N k : ℕ) :
    dist (grid t N (k+1)) (grid t N k) = t / N := by
  rw [Real.dist_eq, grid, grid, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
    add_sub_cancel_left, abs_of_nonneg (by positivity)]

def meshAngle (z : ℝ → ℂ) (t : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (Complex.log (z (grid t N (k+1)) / z (grid t N k))).im

def increment (z : ℝ → ℂ) (t : ℝ) : ℝ := limsup (meshAngle z t) atTop

theorem meshAngle_eventually {z L : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn L (Icc 0 t)) (he : ∀ s ∈ Icc 0 t, cexp (L s) = z s) :
    ∀ᶠ N in atTop, meshAngle z t N = (L t).im - (L 0).im := by
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) Real.pi Real.pi_pos
  have H : Tendsto (fun N : ℕ => t / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [H.eventually (gt_mem_nhds hd), eventually_gt_atTop 0] with N h hN
  have htN : grid t N N = t := by unfold grid; field_simp
  have h0 : grid t N 0 = 0 := by simp [grid]
  trans ∑ k ∈ Finset.range N, ((L (grid t N (k+1))).im - (L (grid t N k)).im)
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have h1 := grid_mem ht (Nat.succ_le_of_lt hk')
    have h2 := grid_mem ht hk'.le
    have hd' := hu _ h1 _ h2 (by rw [grid_dist ht]; exact h)
    rw [dist_eq_norm] at hd'
    have hm := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hd')
    rw [← he _ h1, ← he _ h2, ← Complex.exp_sub, Complex.log_exp hm.1 hm.2.le, sub_im]
  · rw [Finset.sum_range_sub (fun k => (L (grid t N k)).im), htN, h0]

theorem increment_eq {z L : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn L (Icc 0 t)) (he : ∀ s ∈ Icc 0 t, cexp (L s) = z s) :
    increment z t = (L t).im - (L 0).im :=
  (tendsto_const_nhds.congr' ((meshAngle_eventually ht hc he).mono fun _ h => h.symm)).limsup_eq

theorem log_lift {z : ℝ → ℂ} (hc : ContinuousOn z (Ici 0)) (hn : ∀ t, 0 ≤ t → z t ≠ 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ L 0 = Complex.log (z 0) ∧ ∀ t, 0 ≤ t → cexp (L t) = z t := by
  let g : C(ℝ, ℂ) := ⟨fun t => z (max t 0),
    hc.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)⟩
  have he : cexp (Complex.log (z 0)) = g 0 := by simp [g, exp_log (hn _ le_rfl)]
  obtain ⟨L, ⟨h0, h⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts g he
    (fun t => hn _ (le_max_right t 0))
  exact ⟨L, L.continuous, h0, fun t ht => by simpa [g, max_eq_left ht] using congrFun h t⟩

theorem increment_continuous {z : ℝ → ℂ} (hc : ContinuousOn z (Ici 0))
    (hn : ∀ t, 0 ≤ t → z t ≠ 0) : ContinuousOn (increment z) (Ici 0) := by
  obtain ⟨L, hL, _, he⟩ := log_lift hc hn
  exact (hL.im.sub continuous_const).continuousOn.congr fun t ht =>
    increment_eq ht hL.continuousOn (fun s hs => he s hs.1)

theorem increment_measurable {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ → Ω → ℂ}
    {t : ℝ} (ht : 0 ≤ t) (hm : ∀ s ∈ Icc 0 t, Measurable (Z s)) :
    Measurable (fun ω => increment (fun s => Z s ω) t) := by
  apply Measurable.limsup (f := fun N ω => meshAngle (fun s => Z s ω) t N)
  intro N
  refine Finset.measurable_fun_sum _ fun k hk => ?_
  have h := Finset.mem_range.mp hk
  exact Complex.measurable_im.comp (Complex.measurable_log.comp
    ((hm _ (grid_mem ht (Nat.succ_le_of_lt h))).div (hm _ (grid_mem ht h.le))))


@[simp] theorem increment_zero (z : ℝ → ℂ) : increment z 0 = 0 := by
  have H (N : ℕ) : meshAngle z 0 N = 0 := by
    by_cases h : z 0 = 0 <;> simp [meshAngle, grid, h]
  exact ((tendsto_const_nhds (x := (0 : ℝ))).congr'
    (Eventually.of_forall fun N => (H N).symm)).limsup_eq

theorem increment_local {z : ℝ → ℂ} (hc : ContinuousOn z (Ici 0))
    (hn : ∀ t, 0 ≤ t → z t ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ s in 𝓝[Ici 0] t, increment z s = localPhase (increment z t) (z t) (z s) := by
  obtain ⟨L, hL, _, he⟩ := log_lift hc hn
  have h : ∀ᶠ s in 𝓝 t, (L s - L t).im ∈ Ioo (-Real.pi) Real.pi :=
    ((hL.sub continuous_const).im.continuousAt).eventually
      (isOpen_Ioo.mem_nhds (by simp [Real.pi_pos]))
  filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with s hs h'
  have eq (u : ℝ) (hu : 0 ≤ u) : increment z u = (L u).im - (L 0).im :=
    increment_eq hu hL.continuousOn (fun v hv => he v hv.1)
  rw [localPhase, eq s hs, eq t ht, ← he t ht, ← he s hs, ← Complex.exp_sub,
    Complex.log_exp h'.1 h'.2.le, sub_im]
  ring

theorem increment_phase {z : ℝ → ℂ} (hc : ContinuousOn z (Ici 0))
    (hn : ∀ t, 0 ≤ t → z t ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (‖z t‖ : ℂ) * cexp (↑(Complex.arg (z 0) + increment z t) * I) = z t := by
  obtain ⟨L, hL, h0, he⟩ := log_lift hc hn
  have hi : increment z t = (L t).im - (L 0).im :=
    increment_eq ht hL.continuousOn (fun v hv => he v hv.1)
  rw [hi, h0, log_im, add_sub_cancel, ← he t ht, norm_exp, ofReal_exp, ← Complex.exp_add,
    re_add_im]

end FlagAreas.Geometry
