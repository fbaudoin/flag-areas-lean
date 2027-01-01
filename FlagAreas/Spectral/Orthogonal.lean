module

public import FlagAreas.Spectral.Action

/-! Uniqueness of exponential series and the orthogonal projection identity. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet

@[expose] public noncomputable section

namespace FlagAreas.Spectral

variable {n : ℕ} {u x y : Coord n} {a t : ℝ} {d i : ℕ}
variable {Q : ℝ → ProbabilityMeasure (Coord n)} {μ : Measure (Coord n)} {s : ℝ}

theorem unique_series {L c : ℕ → ℝ} (hl : StrictMono L)
    (hs : Summable fun i => c i * Real.exp (-L i * 1))
    (h : ∀ t : ℝ, 0 < t → ∑' i, c i * Real.exp (-L i * t) = 0)
    (j : ℕ) : c j = 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    let f (t : ℝ) (i : ℕ) := c i * Real.exp (-L i * 1) * Real.exp ((L j - L i) * t)
    let g (i : ℕ) := if i = j then c i * Real.exp (-L i * 1) else 0
    have H : Tendsto (fun t => ∑' i, f t i) atTop (𝓝 (∑' i, g i)) := by
      refine tendsto_tsum_of_dominated_convergence (f := f) hs.norm ?_ ?_
      · intro i
        rcases lt_trichotomy i j with hi|rfl|hi
        · simp [f,g,ih i hi]
        · simp [f,g]
        have he := Real.tendsto_exp_atBot.comp
          ((tendsto_const_mul_atBot_of_neg (sub_neg.mpr (hl hi))).mpr
            (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id))
        simpa [f,g,hi.ne',Function.comp_def] using he.const_mul (c i * Real.exp (-L i * 1))
      · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht i
        rcases lt_or_ge i j with hi|hi
        · simp [f,ih i hi]
        unfold f
        rw [norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hl.monotone hi)) ht))
    have Z : Tendsto (fun t => ∑' i, f t i) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      have he (i : ℕ) : f t i = c i * Real.exp (-L i * (1+t)) * Real.exp (L j * t) := by
        unfold f
        rw [mul_assoc,← Real.exp_add,mul_assoc,← Real.exp_add]
        ring_nf
      simp_rw [he,tsum_mul_right,h _ (by linarith : 0 < 1+t),zero_mul]
    have K := tendsto_nhds_unique H Z
    unfold g at K
    rw [tsum_ite_eq] at K
    exact (mul_eq_zero.mp K).resolve_right (Real.exp_pos _).ne'

theorem series_summable [IsProbabilityMeasure μ] (hs : ∀ᵐ z ∂μ, Simplex z)
    (hn : 0 < n) (hx : Simplex x) (u : Coord n) (ht : 0 < t)
    {f : Coord n → ℝ} (hf : Continuous f) :
    Summable fun i => (∫ z, block u x z i * f z ∂μ) * Real.exp (-loss u i * t) := by
  apply Summable.of_norm_bounded (summable_integrals hs hn hx u ht hf)
  intro i
  rw [← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  exact le_of_eq (integral_congr_ae (.of_forall fun z => by unfold term;ring_nf))

theorem projection (ref : Reference μ) (h : JacobiLaw u x Q) (hn : 0 < n)
    (hx : Simplex x) (hy : Simplex y) (i j : ℕ) :
    ∫ z, block u x z j * block u z y i ∂law u μ = if j = i then block u x y i else 0 := by
  have := ref.probability u hn
  let c (k : ℕ) := ∫ z, block u x z k * block u z y i ∂law u μ
  let b (k : ℕ) := if k = i then block u x y i else 0
  have he (t : ℝ) (ht : 0 < t) :
      ∑' k, c k * Real.exp (-loss u k * t) = term u x y i t := by
    rw [← action h hn hy ht.le i,integrate ref h hn hx ht,
      integrate_series ((ref.law_inside u).mono fun _ hz => hz.simplex)
        hn hx u ht (block_left u y hn i)]
  have hs (t : ℝ) (ht : 0 < t) : Summable (fun k => c k * Real.exp (-loss u k * t)) :=
    series_summable ((ref.law_inside u).mono fun _ hz => hz.simplex)
      hn hx u ht (block_left u y hn i)
  have hb (t : ℝ) : Summable (fun k => b k * Real.exp (-loss u k * t)) := by
    apply summable_of_ne_finset_zero (s := {i})
    intro k hk
    simp [b,show k ≠ i by simpa using hk]
  apply sub_eq_zero.mp
  refine unique_series (c := fun k => c k - b k) (loss_strict u hn) ?_ ?_ j
  · simp_rw [sub_mul]
    exact (hs 1 zero_lt_one).sub (hb 1)
  · intro t ht
    simp_rw [sub_mul]
    rw [(hs t ht).tsum_sub (hb t),he t ht]
    simp [b,ite_mul,term]

end FlagAreas.Spectral
