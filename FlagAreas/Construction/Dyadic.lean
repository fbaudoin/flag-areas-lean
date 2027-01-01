module

public import FlagAreas.Area.Probability
public import Mathlib.Algebra.Order.Floor.Semifield

/-! Dyadic approximations for continuous modifications on the positive half-line. -/

open Filter Topology Set

@[expose] public noncomputable section

namespace FlagAreas.Construction.Dyadic

def point (n k : ℕ) : ℝ := (k : ℝ) / 2^n

def idx (n : ℕ) (t : ℝ) := ⌊t * (2:ℝ)^n⌋₊

def sample (n : ℕ) (t : ℝ) := point n (idx n t)

theorem sample_bounds (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    sample n t ∈ Icc 0 t ∧ t - sample n t ≤ (1/2 : ℝ)^n := by
  have H := Nat.floor_le (show 0 ≤ t * (2:ℝ)^n by positivity)
  have K := Nat.lt_floor_add_one (t * (2:ℝ)^n)
  unfold sample point idx
  refine ⟨⟨by positivity, (div_le_iff₀ (by positivity)).mpr H⟩, ?_⟩
  rw [sub_le_iff_le_add, div_pow, one_pow, ← add_div, le_div_iff₀ (by positivity)]
  linarith

theorem point_step (n k : ℕ) : point n (k+1) - point n k = (1/2 : ℝ)^n := by
  simp [point, add_div]

theorem idx_bound {t : ℝ} {m : ℕ} (ht : t ≤ m) (n : ℕ) :
    idx n t ≤ m * 2^n := by
  have h : t * (2:ℝ)^n ≤ (↑(m * 2^n : ℕ) : ℝ) := by
    push_cast
    gcongr
  simpa only [idx, Nat.floor_natCast] using Nat.floor_mono h

theorem idx_next (n : ℕ) (t : ℝ) :
    idx (n+1) t = 2 * idx n t ∨ idx (n+1) t = 2 * idx n t + 1 := by
  have he : idx (n+1) t / 2 = idx n t := by
    unfold idx
    rw [← Nat.floor_div_natCast]
    congr 1
    push_cast
    ring
  omega

theorem idx_close (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h : t - s < (1/2 : ℝ)^n) : idx n t = idx n s ∨ idx n t = idx n s + 1 := by
  have H : idx n s ≤ idx n t := Nat.floor_mono (by gcongr)
  have K : idx n t < idx n s + 2 := by
    rw [div_pow, one_pow, lt_div_iff₀ (by positivity)] at h
    apply Nat.lt_of_not_ge
    intro he
    have hc : (idx n s : ℝ) + 2 ≤ (idx n t : ℝ) := by exact_mod_cast he
    have ht := hs.trans hst
    have hm : (idx n t : ℝ) ≤ t * 2^n := Nat.floor_le (by positivity)
    have hl : s * 2^n < (idx n s : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  omega

def rate : ℝ := 9/10
theorem rate_pos : 0 < rate := by norm_num [rate]
theorem rate_lt : rate < 1 := by norm_num [rate]

variable {S : Type*} [MetricSpace S] {x : ℝ → S} {m n : ℕ}

def Fine (x : ℝ → S) (m n : ℕ) : Prop :=
  ∀ k, k ≤ m * 2^n → dist (x (point n k)) (x (point n (k+1))) ≤ rate^n

def Good (x : ℝ → S) : Prop := ∀ m : ℕ, ∀ᶠ n in atTop, Fine x m n

theorem Fine.step (h : Fine x m (n+1)) {t : ℝ} (ht : t ≤ m) :
    dist (x (sample n t)) (x (sample (n+1) t)) ≤ rate^n := by
  have he : sample n t = point (n+1) (2 * idx n t) := by
    unfold sample point
    push_cast
    rw [pow_succ]
    field_simp
  rw [he, sample]
  rcases idx_next n t with h₁ | h₁
  · rw [h₁, dist_self]
    exact pow_nonneg rate_pos.le _
  · rw [h₁]
    have hb := idx_bound ht (n+1)
    rw [h₁] at hb
    exact (h _ (by omega)).trans (pow_le_pow_of_le_one rate_pos.le rate_lt.le (Nat.le_succ n))

theorem Fine.near (h : Fine x m n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ m)
    (hd : t - s < (1/2 : ℝ)^n) : dist (x (sample n s)) (x (sample n t)) ≤ rate^n := by
  unfold sample
  rcases idx_close n hs hst hd with h₁ | h₁
  · rw [h₁, dist_self]
    exact pow_nonneg rate_pos.le _
  · rw [h₁]
    exact h _ (idx_bound (hst.trans ht) n)


variable [Nonempty S]

def version (x : ℝ → S) (t : ℝ) : S := limUnder atTop (fun n => x (sample n t))

variable [CompleteSpace S]

theorem Good.limit (h : Good x) (t : ℝ) :
    Tendsto (fun n => x (sample n t)) atTop (𝓝 (version x t)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt t
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h m)
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  apply (summable_nat_add_iff N).mp
  refine Summable.of_nonneg_of_le (fun _ => dist_nonneg) (fun k => ?_)
    ((summable_nat_add_iff N).mpr (summable_geometric_of_lt_one rate_pos.le rate_lt))
  exact (hN (k+N+1) (by omega)).step hm.le

theorem Good.bound (h : Good x) {t : ℝ} (ht : t ≤ m)
    (hn : ∀ k ≥ n, Fine x m k) :
    dist (x (sample n t)) (version x t) ≤ rate^n / (1-rate) := by
  have H (k : ℕ) :
      dist (x (sample (n+k) t)) (x (sample (n+(k+1)) t)) ≤ rate^n * rate^k := by
    rw [← pow_add, ← add_assoc]
    exact (hn _ (by omega)).step ht
  have L := (h.limit t).comp (tendsto_add_atTop_nat n)
  have he : Tendsto (fun k => x (sample (n+k) t)) atTop (𝓝 (version x t)) := by
    simpa only [Function.comp_def, Nat.add_comm] using L
  exact dist_le_of_le_geometric_of_tendsto₀ rate _ rate_lt H he

theorem Good.continuous (h : Good x) : ContinuousOn (version x) (Ici 0) := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt t
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h m)
  have L := tendsto_pow_atTop_nhds_zero_of_lt_one rate_pos.le rate_lt
  obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop N).and
    (L.eventually (gt_mem_nhds (show 0 < ε/21 by positivity)))).exists
  refine ⟨min ((1/2:ℝ)^n) (m-t), lt_min (by positivity) (sub_pos.mpr hm), ?_⟩
  intro s h₀ hdist
  rw [Real.dist_eq, abs_lt, lt_min_iff] at hdist
  have hsm : s ≤ m := by linarith [hdist.2.2]
  have H : dist (x (sample n s)) (x (sample n t)) ≤ rate^n := by
    rcases le_total s t with hst | hst
    · have hmin := min_le_left ((1/2:ℝ)^n) ((m:ℝ)-t)
      exact (hN n hn).near h₀ hst hm.le (by linarith [hdist.1])
    · rw [dist_comm]
      exact (hN n hn).near ht hst hsm hdist.2.1
  have hb := h.bound hsm (n := n) (fun k hk => hN k (hn.trans hk))
  have hc := h.bound hm.le (n := n) (fun k hk => hN k (hn.trans hk))
  rw [dist_comm] at hb
  refine lt_of_le_of_lt (dist_triangle4 _ (x (sample n s)) (x (sample n t)) _) ?_
  rw [show 1-rate = 1/10 by norm_num [rate], one_div, div_inv_eq_mul] at hb hc
  linarith

end FlagAreas.Construction.Dyadic
