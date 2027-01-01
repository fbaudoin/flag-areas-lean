module

public import FlagAreas.Construction.Moments

/-! Compact limits of walks with vanishing time step and increasing horizon. -/

open Filter MeasureTheory Topology
open FlagAreas.Construction.Dyadic

@[expose] public noncomputable section

namespace FlagAreas.Construction

def mesh (n : ℕ) := (1/2 : ℝ)^n

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_zero : Tendsto mesh atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem sample_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => sample n t) atTop (𝓝 t) := by
  have H := (tendsto_const_nhds (x := t)).sub mesh_zero
  rw [sub_zero] at H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le H tendsto_const_nhds
    (fun n => sub_le_comm.mp (sample_bounds n ht).2) (fun n => (sample_bounds n ht).1.2)

theorem idx_mono (n : ℕ) : Monotone (idx n) := by
  intro s t h
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right h (by positivity))

theorem elapsed (n : ℕ) (s t : ℝ) :
    mesh n * (idx n t - idx n s : ℝ) = sample n t - sample n s := by
  simp only [mesh, div_pow, one_pow, sample, point]
  ring

variable {S D : Type*} [Fintype D] [Nonempty D] [MetricSpace S]

def laws (a : S) (J : ℕ → S → D → S) (n : ℕ) :=
  Walk.law a (J n) (n * 2^n) (idx n)

structure Limit (a : S) (J : ℕ → S → D → S) (P : Measure (Raw ℝ S))
    (l : Filter ℕ) : Prop where
  finer : l ≤ atTop
  weak : ∀ f : Raw ℝ S → ℝ, Continuous f →
    Tendsto (fun n => ∫ x, f x ∂(laws a J n : Measure _)) l (𝓝 (∫ x, f x ∂P))

theorem limit_exists [CompactSpace S] (a : S) (J : ℕ → S → D → S) :
    ∃ (P : ProbabilityMeasure (Raw ℝ S)) (l : Filter ℕ), l.NeBot ∧ Limit a J P l := by
  obtain ⟨P,l,hl,h,hP⟩ := Raw.limit (laws a J)
  exact ⟨P,l,hl,h,hP⟩

structure Control (J : ℕ → S → D → S) (q : S → S → ℝ) (C : ℝ) : Prop where
  continuous : Continuous (Function.uncurry q)
  dominates : ∀ x y, dist x y ^ 2 ≤ q x y
  bounds : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Walk.Bounds (J n) q C (mesh n) ε

variable {a : S} {J : ℕ → S → D → S} {P : Measure (Raw ℝ S)}
    {l : Filter ℕ} [l.NeBot] {q : S → S → ℝ} {C : ℝ}

theorem Limit.moment (h : Limit a J P l) (b : Control J q C)
    {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    (∫ x, q (Raw.eval s x) (Raw.eval t x) ^ 2 ∂P) ≤ (C * (t-s))^2 := by
  have he (ε : ℝ) (hε : 0 < ε) :
      (∫ x, q (Raw.eval s x) (Raw.eval t x) ^ 2 ∂P) ≤ (C * (t-s))^2 + ε * (t-s) := by
    have H := ((sample_limit (hs.trans ht)).sub (sample_limit hs)).mono_left h.finer
    apply le_of_tendsto_of_tendsto
      (h.weak _ ((b.continuous.comp ((Raw.continuous_eval s).prodMk
        (Raw.continuous_eval t))).pow 2))
      (((tendsto_const_nhds.mul H).pow 2).add (tendsto_const_nhds.mul H))
    filter_upwards [(b.bounds ε hε).filter_mono h.finer,
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)).filter_mono h.finer]
      with n hn hnt
    unfold laws
    rw [Walk.integral_law, ← elapsed, ← mul_assoc, ← mul_assoc]
    exact (Walk.moments a (J n) hn (idx_mono n ht) (idx_bound hnt n)).2
  have H := tendsto_const_nhds (x := (C * (t-s))^2) (f := 𝓝[>] (0:ℝ))
  have K := H.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (t-s))
  simpa using ge_of_tendsto K (eventually_mem_nhdsWithin.mono fun ε hε => he ε hε)

variable [CompactSpace S] [IsProbabilityMeasure P]

theorem Limit.fourth [MeasurableSpace S] [BorelSpace S]
    (h : Limit a J P l) (b : Control J q C) :
    Fourth P Raw.eval (C^2) := by
  refine ⟨sq_nonneg _, fun t _ => (Raw.continuous_eval t).measurable,
    fun s t _ _ => Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (.of_compactSpace _), ?_⟩
  intro s t hs ht
  rw [← mul_pow]
  apply le_trans _ (h.moment b hs ht)
  refine integral_mono (Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (.of_compactSpace _)) (((b.continuous.comp ((Raw.continuous_eval s).prodMk
      (Raw.continuous_eval t))).pow 2).integrable_of_hasCompactSupport
        (.of_compactSpace _)) ?_
  intro x
  dsimp only [Function.comp_apply, Function.uncurry]
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (b.dominates _ _) 2

theorem Limit.initial (h : Limit a J P l) :
    ∀ᵐ x ∂P, Raw.eval 0 x = a := by
  have hc : Continuous (fun x : Raw ℝ S => dist (Raw.eval 0 x) a) := by fun_prop
  have hz : (∫ x, dist (Raw.eval 0 x) a ∂P) = 0 := by
    apply tendsto_nhds_unique (h.weak _ hc)
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    unfold laws
    rw [Walk.integral_law]
    simp only [idx, zero_mul, Nat.floor_zero, Raw.eval_mk]
    rw [Walk.restrict a (J n) (Nat.zero_le _) (by
      intro x y he
      simp only [he 0 le_rfl])]
    simp [Walk.E, Walk.run]
  simpa only [EventuallyEq, Pi.zero_apply, dist_eq_zero] using
    (integral_eq_zero_iff_of_nonneg (fun _ => dist_nonneg)
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).mp hz

end FlagAreas.Construction
