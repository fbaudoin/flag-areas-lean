module

public import FlagAreas.Lamperti.Observed

/-! The inverse clock removes the random factor in the Fourier drift. -/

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

def flat (Z : ℝ → Ω → Row n) (L : Form n) :=
  corrected (fun t w => wave L (Z t w)) (fun t w => symbol L * wave L (Z t w))

omit m in
theorem flat_bound (Z : ℝ → Ω → Row n) (L : Form n) (w : Ω) (ht : 0 ≤ t) :
    ‖flat Z L t w‖ ≤ 1 + ‖symbol L‖ * t := by
  refine (norm_sub_le _ _).trans (add_le_add (wave_norm L _).le (integral_bound ht ?_))
  intro s _
  rw [norm_mul,wave_norm,mul_one]

section

variable (hn : 2 ≤ n) (h : Driver Q B)
include hn h

theorem inverse_time (r : ℝ) (y : Γ) (hs : 0 ≤ s) :
    τ n B r (time B r (speed n) s y) y = s := by
  have H := h.regular (speed_pos hn) r y
  have he : 0 ≤ time B r (speed n) s y := by simpa [time] using (Clock.strict H.cont).monotone hs
  rw [τ,max_eq_left he]
  exact H.left _

theorem time_tau (r : ℝ) (y : Γ) (ht : 0 ≤ t) :
    time B r (speed n) (τ n B r t y) y = t := by
  rw [τ,max_eq_left ht]
  exact (h.regular (speed_pos hn) r y).eq ht

omit m in
theorem time_change (r : ℝ) (G : Ω → Pinned.Path n) (L : Form n) (w : Ω × Γ) (hs : 0 ≤ s) :
    fourier B r G L s w = flat (process B r G) L (time B r (speed n) s w.2) w := by
  let Z := process B r G
  let d (u : ℝ) := time B r (speed n) u w.2
  have he (u : ℝ) (hu : 0 ≤ u) : Z (d u) w = point B r G u w := by
    simp only [Z,d,process,radial,inverse_time hn h r w.2 hu,point]
  let g (t : ℝ) := symbol L * wave L (Z t w)
  have hc : Continuous g := continuous_const.mul
    ((wave_cont L).comp (process_cont hn h r G w))
  let J (u : ℝ) := ∫ t in (0:ℝ)..d u, g t
  have hd (u : ℝ) (hu : u ∈ uIcc 0 s) :
      HasDerivAt J (force B r G L (wave L) u w) u := by
    rw [uIcc_of_le hs] at hu
    have H := (intervalIntegral.integral_hasDerivAt_right (a := 0) (b := d u)
      (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).scomp u
      (h.time_deriv r (speed n) u w.2)
    change HasDerivAt J ((radius B r (speed n) u w.2 ^ 2) • g (d u)) u at H
    unfold g at H
    rw [Complex.real_smul,mul_comm,he u hu.1] at H
    exact H
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((force_cont h r G w L (wave_cont L)).intervalIntegrable _ _)
  have hj : J 0 = 0 := by simp [J,d,time]
  rw [hj,sub_zero] at hi
  change wave L (point B r G s w) - _ = wave L (Z (d s) w) - J s
  rw [he s hs,hi]

omit m in
theorem physical_bound (r : ℝ) (G : Ω → Pinned.Path n) (L : Form n) (w : Ω × Γ)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hst : s ≤ τ n B r t w.2) :
    ‖fourier B r G L s w‖ ≤ 1 + ‖symbol L‖ * t := by
  have H := h.regular (speed_pos hn) r w.2
  have he : 0 ≤ time B r (speed n) s w.2 := by simpa [time] using (Clock.strict H.cont).monotone hs
  have hl : time B r (speed n) s w.2 ≤ t :=
    ((Clock.strict H.cont).monotone hst).trans_eq (time_tau hn h r w.2 ht)
  rw [time_change hn h r G L w hs]
  exact (flat_bound _ _ _ he).trans (by gcongr)

end

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Row n}

theorem flat_zero (hn : 2 ≤ n) (p : Round P ℱ X G z) (h : Driver Q B)
    (r : ℝ) (L : Form n) (hs : 0 ≤ s) (hst : s ≤ t)
    {A : Set (Ω × Γ)} (ha : MeasurableSet[known (process B r G) s] A) :
    MeanZero (P.prod Q) (gain A (fun _ => s) (fun _ => t) (flat (process B r G) L)) := by
  let U (v : ℝ) (w : Ω × Γ) := τ n B r v w.2
  let M := fourier B r G L
  let Z := process B r G
  have hn' (v : ℝ) (w : Ω × Γ) : 0 ≤ U v w :=
    (h.regular (speed_pos hn) r _).nonneg (le_max_right v 0)
  have hz (N : ℕ) := (fourier_fair hn p h r L).sample (fourier_dominated hn h r G L)
    (active hn p h r t ha) (hn' s) (fun w => tau_mono hn h r _ hst) (Nat.cast_nonneg N)
  have hb (v : ℝ) (hv : 0 ≤ v) (hvt : v ≤ t) :
      ∀ᵐ w ∂P.prod Q, (∀ N : ℕ, ‖M (min N (U v w)) w‖ ≤ 1 + ‖symbol L‖ * t) ∧
        Tendsto (fun N : ℕ => M (min N (U v w)) w) atTop (𝓝 (flat Z L v w)) := by
    filter_upwards with w
    refine ⟨fun N => physical_bound hn h r G L w (hs.trans hst)
      (le_min (Nat.cast_nonneg _) (hn' v w))
      ((min_le_right _ _).trans (tau_mono hn h r _ hvt)),tendsto_const_nhds.congr' ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (U v w))] with N hN
    rw [min_eq_right hN]
    unfold M U
    rw [time_change hn h r G L w (hn' v w),time_tau hn h r w.2 hv]
  exact MeanZero.gain_limit (integrable_const _) hz (hb t (hs.trans hst) le_rfl) (hb s hs hst)

end FlagAreas.Lamperti
