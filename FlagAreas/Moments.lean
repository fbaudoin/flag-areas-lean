module

public import FlagAreas.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Topology MeasureTheory Set

@[expose] public section

namespace FlagAreas

private theorem relaxation_upper {f g : ℝ → ℝ} {b L : ℝ} (hb : 0 < b)
    (ode : ∀ t, 0 < t → HasDerivAt f (b * (g t - f t)) t)
    (hg : Tendsto g atTop (𝓝 L)) {a : ℝ} (ha : L < a) :
    ∀ᶠ t in atTop, f t < a := by
  obtain ⟨c, hc, hca⟩ := exists_between ha
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0 : ℝ)).and (hg.eventually (gt_mem_nhds hc)))
  let F (t : ℝ) := Real.exp (b * t) * (f t - c)
  have D (t : ℝ) (ht : t ∈ Ici T) :
      HasDerivAt F (Real.exp (b * t) * b * (g t - c)) t := by
    convert (((hasDerivAt_id' t).const_mul b).exp.mul
      ((ode t (hT t ht).1).sub_const c)) using 1
    ring
  have hm : AntitoneOn F (Ici T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
      (fun t ht => (D t ht).continuousAt.continuousWithinAt)
      (fun t ht => (D t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (hT t (interior_subset ht)).2.le)
  have he : Tendsto (fun t : ℝ => F T / Real.exp (b * t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop hb))
  filter_upwards [eventually_ge_atTop T, he.eventually
    (gt_mem_nhds (sub_pos.mpr hca))] with t ht he'
  have h : f t - c ≤ F T / Real.exp (b * t) := by
    rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hm (mem_Ici.mpr le_rfl) ht ht
  linarith only [h.trans_lt he']

private theorem relaxation {f g : ℝ → ℝ} {b L : ℝ} (hb : 0 < b)
    (ode : ∀ t, 0 < t → HasDerivAt f (b * (g t - f t)) t)
    (hg : Tendsto g atTop (𝓝 L)) : Tendsto f atTop (𝓝 L) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun _ ha => relaxation_upper hb ode hg ha⟩
  have hn : ∀ t, 0 < t → HasDerivAt (fun x => -f x) (b * (-g t - -f t)) t := by
    intro t ht
    convert (ode t ht).neg using 1
    ring
  simpa using relaxation_upper hb hn hg.neg (neg_lt_neg ha)

/-- Moment equations for (1 − λⱼ)^k under the radial generator 2 Ĝ.
The parameter d is n − 1. -/
def JacobiMoments (d : ℝ) (m : ℕ → ℝ → ℝ) : Prop :=
  (∀ t, 0 < t → m 0 t = 1) ∧ ∀ k : ℕ, ∀ t, 0 < t →
    HasDerivAt (m (k + 1)) (2 * (k + 1 : ℝ) *
      ((d + k) * m k t - (d + k + 1) * m (k + 1) t)) t

theorem JacobiMoments.limit {d : ℝ} (hd : 0 < d) {m : ℕ → ℝ → ℝ}
    (h : JacobiMoments d m) (k : ℕ) :
    Tendsto (m k) atTop (𝓝 (d / (d + k))) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, add_zero, div_self hd.ne']
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun t ht => (h.1 t ht).symm)
  | succ k ih =>
    have H := ih.const_mul ((d + k) / (d + k + 1))
    have he : (d + k) / (d + k + 1) * (d / (d + k)) = d / (d + ↑(k + 1 : ℕ)) := by
      push_cast
      rw [← add_assoc]
      field_simp
    rw [he] at H
    refine relaxation (b := 2 * (k + 1 : ℝ) * (d + k + 1)) (by positivity) ?_ H
    intro t ht
    convert h.2 k t ht using 1
    field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Moments of the distance from the opposite vertex in a single coordinate. -/
noncomputable def radialMoment (P : Measure Ω) (Y : ℝ → Ω → Fin n → ℝ)
    (j : Fin n) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ ω, (1 - Y t ω j) ^ k ∂P

theorem avoidsBoundary_of_moments {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → Fin n → ℝ} (hY : ∀ t j, Measurable fun ω => Y t ω j)
    (box : ∀ t, 0 < t → ∀ᵐ ω ∂P, ∀ j, Y t ω j ∈ Icc (0 : ℝ) 1)
    {d : ℝ} (hd : 0 < d)
    (mom : ∀ j, JacobiMoments d (radialMoment P Y j)) :
    AvoidsBoundary P Y := by
  intro ε hε
  have decay : Tendsto (fun k : ℕ => d / (d + k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ))
      (fun _ => le_add_of_nonneg_left hd.le) tendsto_natCast_atTop_atTop)
  have lim : Tendsto (fun k : ℕ => ∑ _j : Fin n, 2 * (d / (d + k))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin n)) (fun _ _ => decay.const_mul 2)
  obtain ⟨k, hk⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  have hc : ContinuousAt (fun r : ℝ => (1 - r) ^ k) 0 := by fun_prop
  have hc' := hc.eventually (lt_mem_nhds (show (1 : ℝ) / 2 < (1 - 0) ^ k by simp; norm_num))
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hlt1 : ∀ᶠ r : ℝ in 𝓝 0, r < 1 := gt_mem_nhds zero_lt_one
  obtain ⟨δ, hδ, hsmall, hlt⟩ := (hpos.and ((hc'.filter_mono nhdsWithin_le_nhds).and
    (hlt1.filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨δ, ⟨hδ, hlt.le⟩, ?_⟩
  have sumlim := tendsto_finsetSum (Finset.univ : Finset (Fin n))
    (fun j _ => ((mom j).limit hd k).const_mul 2)
  filter_upwards [eventually_gt_atTop (0 : ℝ), sumlim.eventually (gt_mem_nhds hk)] with t ht hs
  rw [Set.ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans_lt ((Finset.sum_le_sum ?_).trans_lt hs)
  intro j _
  let f (ω : Ω) := (1 - Y t ω j) ^ k
  have h0 : ∀ᵐ ω ∂P, 0 ≤ f ω :=
    (box t ht).mono fun ω h => pow_nonneg (sub_nonneg.mpr (h j).2) k
  have hi : Integrable f P := by
    refine (integrable_const (1 : ℝ)).mono' (by unfold f; fun_prop) ?_
    filter_upwards [box t ht, h0] with ω h hpos
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    exact pow_le_one₀ (sub_nonneg.mpr (h j).2) (sub_le_self _ (h j).1)
  have hp := mul_meas_ge_le_integral_of_nonneg h0 hi (1 / 2)
  have sub : {ω | Y t ω j < δ} ⊆ {ω | 1 / 2 ≤ f ω} := by
    intro ω hω
    exact hsmall.le.trans (pow_le_pow_left₀ (sub_nonneg.mpr hlt.le)
      (sub_le_sub_left (le_of_lt hω) 1) k)
  apply (measureReal_mono (μ := P) sub).trans
  change _ ≤ 2 * ∫ ω, f ω ∂P
  linarith only [hp]

/-- One-coordinate restriction of the radial generator, with d = n − 1. -/
noncomputable def radialGenerator (d : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * (x * (1 - x) * deriv (deriv f) x + (1 - (d + 1) * x) * deriv f x)

theorem radialGenerator_power (d x : ℝ) (k : ℕ) :
    radialGenerator d (fun y => (1 - y) ^ (k + 1)) x =
      2 * (k + 1 : ℝ) * ((d + k) * (1 - x) ^ k -
        (d + k + 1) * (1 - x) ^ (k + 1)) := by
  have D (t : ℝ) (l : ℕ) : HasDerivAt (fun y : ℝ => (1 - y) ^ l)
      (l * (1 - t) ^ (l - 1) * -1) t := ((hasDerivAt_id' t).const_sub (1 : ℝ)).pow l
  have df : deriv (fun y : ℝ => (1 - y) ^ (k + 1)) =
      fun y => (k + 1 : ℝ) * (1 - y) ^ k * (-1) := by
    funext y
    simpa using (D y (k + 1)).deriv
  unfold radialGenerator
  rw [df, (((D x k).const_mul (k + 1 : ℝ)).mul_const (-1)).deriv]
  cases k with
  | zero => simp; ring
  | succ k => simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]; ring

/-- Dynkin's expectation identity on powers suffices for the recurrence. -/
theorem moments_of_generator {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → Fin n → ℝ} (hY : ∀ t j, Measurable fun ω => Y t ω j)
    (box : ∀ t, 0 < t → ∀ᵐ ω ∂P, ∀ j, Y t ω j ∈ Icc (0 : ℝ) 1)
    {d : ℝ} (j : Fin n)
    (dynkin : ∀ (k : ℕ) (t : ℝ), 0 < t → HasDerivAt (radialMoment P Y j (k + 1))
      (∫ ω, radialGenerator d (fun y => (1 - y) ^ (k + 1)) (Y t ω j) ∂P) t) :
    JacobiMoments d (radialMoment P Y j) := by
  refine ⟨fun t _ => by simp [radialMoment], ?_⟩
  intro k t ht
  have hi (l : ℕ) : Integrable (fun ω => (1 - Y t ω j) ^ l) P := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [box t ht] with ω h
    have h0 := sub_nonneg.mpr (h j).2
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 l)]
    exact pow_le_one₀ h0 (sub_le_self _ (h j).1)
  have H := dynkin k t ht
  simp_rw [radialGenerator_power] at H
  rw [integral_const_mul, integral_sub ((hi k).const_mul _) ((hi (k+1)).const_mul _),
    integral_const_mul, integral_const_mul] at H
  exact H

/-- The area limit for any pair of processes satisfying the integrated
identity and radial generator equations. X is already divided by time. -/
theorem tendsto_limitLaw_of_generator (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : ∀ j, 0 < x j)
    (P : ProbabilityMeasure Ω) (X : ℝ → Ω → State n) (Y : ℝ → Ω → Fin n → ℝ)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t j, Measurable fun ω => Y t ω j)
    (box : ∀ t, 0 < t → ∀ᵐ ω ∂(P : Measure Ω), ∀ j, Y t ω j ∈ Icc (0 : ℝ) 1)
    (dynkin : ∀ j (k : ℕ) (t : ℝ), 0 < t → HasDerivAt (radialMoment P Y j (k + 1))
      (∫ ω, radialGenerator (n - 1 : ℝ) (fun y => (1 - y) ^ (k + 1)) (Y t ω j) ∂(P : Measure Ω)) t)
    (identity : ∀ (u : State n) (t : ℝ), 0 < t →
      (∫ ω, (terminalWeight u t (Y t ω) : ℂ) *
        Complex.exp (↑(inner ℝ (X t ω) u) * Complex.I) ∂(P : Measure Ω)) = (weightedRhs x u t : ℂ)) :
    Tendsto (fun t => P.map (X t)) atTop (𝓝 (limitLaw n)) := by
  have hd : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n from hn))
  exact tendsto_limitLaw_of_boundary hn hx P X Y hX hY box
    (avoidsBoundary_of_moments hY box hd (fun j => moments_of_generator hY box j (dynkin j)))
    identity

end FlagAreas
