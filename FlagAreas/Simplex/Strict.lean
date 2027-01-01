module

public import FlagAreas.Simplex.Uniform

/-! A strictly positive lower bound survives the entrance from infinite degree. -/

open Filter Topology MeasureTheory Set Real
open FlagAreas.Endpoint

@[expose] public noncomputable section

namespace FlagAreas.Dirichlet

variable {n : ℕ}

variable {L : ℕ → ℝ} {F : ℕ → ℝ → ℝ}

theorem minorize (h : Cascade L F) (d : ℕ) {a b C : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C)
    (hi : 0 ≤ F (d+1) a) (hb : a ≤ b)
    (hd : ∀ s, a ≤ s → L (d+1) * C - (L (d+1)-1) * (C * Real.exp (b-s)) ≤
      L (d+1) * F d s) (t : ℝ) (ht : a ≤ t) :
    C * (1 - Real.exp (b-t)) ≤ F (d+1) t := by
  let G (s : ℝ) := C * (1 - Real.exp (b-s))
  have hg (s : ℝ) (_ : s ∈ Ici a) :
      HasDerivWithinAt G (C * Real.exp (b-s)) (Ici a) s := by
    convert (((((hasDerivAt_id' s).const_sub b).exp).const_sub 1).const_mul C).hasDerivWithinAt
      using 1
    ring
  refine scalar_compare (L (d+1)) hg
    (fun s hs => (h d s (ha.trans hs)).mono (Ici_subset_Ici.mpr ha)) ?_ ?_ ht
  · exact (mul_nonpos_of_nonneg_of_nonpos hc
      (sub_nonpos.mpr (Real.one_le_exp_iff.mpr (sub_nonneg.mpr hb)))).trans hi
  · intro s hs
    unfold G
    linarith [hd s hs]

theorem finite_lower (h : Cascade L F) (hL : ∀ i : ℕ, 2 * (i:ℝ)^2 ≤ L i)
    (h₀ : ∀ s, 0 ≤ s → F 0 s = 1) (hp : ∀ d s, 0 ≤ s → 0 ≤ F d s)
    (m : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ s, a ≤ s → C ≤ F m s := by
  induction m generalizing a with
  | zero => exact ⟨1,one_pos,fun s hs => (h₀ s (ha.le.trans hs)).ge⟩
  | succ m ih =>
    obtain ⟨C,hC,hc⟩ := ih (a/2) (by positivity)
    have hL' : 1 ≤ L (m+1) := by
      have hh := hL (m+1)
      push_cast at hh
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    refine ⟨C * (1 - Real.exp (a/2-a)),mul_pos hC
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))),?_⟩
    intro s hs
    apply le_trans _ (minorize h m (a := a/2) (b := a/2) (by positivity) hC.le
      (hp _ _ (by positivity)) le_rfl ?_ s (by linarith))
    · gcongr
    · intro r hr
      exact (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hL') (by positivity))).trans
        (mul_le_mul_of_nonneg_left (hc r hr) (zero_le_one.trans hL'))

theorem tail_lower (h : Cascade L F) (hL : ∀ i : ℕ, 2 * (i:ℝ)^2 ≤ L i)
    (hp : ∀ d s, 0 ≤ s → 0 ≤ F d s) {m : ℕ} {a C : ℝ} (ha : 0 < a)
    (hC : 0 < C) (hc : ∀ s, a ≤ s → C ≤ F m s)
    (d : ℕ) (hd : m ≤ d) (t : ℝ) (ht : a ≤ t) :
    C * (1 - Real.exp (a+tailBound 2 m-tailBound 2 d-t)) ≤ F d t := by
  induction d,hd using Nat.le_induction generalizing t with
  | base =>
    exact (mul_le_of_le_one_right hC.le (sub_le_self _ (Real.exp_pos _).le)).trans (hc t ht)
  | succ d hd ih =>
    apply minorize h d ha.le hC.le (hp _ _ ha.le) _ _ t ht
    · have he : tailBound 2 (d+1) ≤ tailBound 2 m := by
        unfold tailBound
        gcongr
        omega
      linarith
    · intro s hs
      have hr := rate_compare d 1 (by omega) _ (hL (d+1))
      norm_num at hr
      have hl := le_trans (by positivity) (hL (d+1))
      apply le_trans _ (mul_le_mul_of_nonneg_left (ih s hs) hl)
      have he : Real.exp (a+tailBound 2 m-tailBound 2 (d+1)-s) =
          Real.exp (2/((d:ℝ)+1) - 2/((d:ℝ)+1+1)) *
          Real.exp (a+tailBound 2 m-tailBound 2 d-s) := by
        rw [← Real.exp_add]
        congr 1
        unfold tailBound
        push_cast
        ring
      rw [he]
      linarith [mul_le_mul_of_nonneg_right hr
        (mul_nonneg hC.le (Real.exp_pos (a+tailBound 2 m-tailBound 2 d-s)).le)]


theorem cascade_pos (h : Cascade L F) (hL : ∀ i : ℕ, 2 * (i:ℝ)^2 ≤ L i)
    (h₀ : ∀ s, 0 ≤ s → F 0 s = 1) (hp : ∀ d s, 0 ≤ s → 0 ≤ F d s)
    {t z : ℝ} (ht : 0 < t) (hz : Tendsto (fun d => F d t) atTop (𝓝 z)) : 0 < z := by
  obtain ⟨m,hm⟩ := ((tail_limit 2).eventually (gt_mem_nhds (half_pos ht))).exists
  obtain ⟨C,hC,hc⟩ := finite_lower h hL h₀ hp m (t/2) (half_pos ht)
  let b := t/2 + tailBound 2 m - t
  have hb : b < 0 := by unfold b; linarith
  apply lt_of_lt_of_le (mul_pos hC (sub_pos.mpr (Real.exp_lt_one_iff.mpr hb)))
  apply ge_of_tendsto hz
  filter_upwards [eventually_ge_atTop m] with d hd
  refine le_trans ?_ (tail_lower h hL hp (half_pos ht) hC hc d hd t (by linarith))
  have hd' : 0 ≤ tailBound 2 d := by unfold tailBound; positivity
  gcongr
  unfold b
  linarith

theorem heat_pos {u x y : Coord n} {Q : ℝ → ProbabilityMeasure (Coord n)} {t : ℝ}
    (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (hy : Simplex y) (ht : 0 < t) :
    0 < heat u Q t y :=
  cascade_pos (L := loss u) (F := approx u Q y) (fun d => approx_deriv y d h hn hy)
    (loss_bound u hn) (fun _ hs => approx_zero y h hn hs)
    (fun d _ hs => approx_nonneg y d h hn hy hs) ht (tendsto_heat h hn hx hy ht)

end FlagAreas.Dirichlet
