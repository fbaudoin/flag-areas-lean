module

public import FlagAreas.Area.Parameter

/-! Sums of integrated errors vanish when their continuous drift
vanishes on the diagonal, uniformly over compact auxiliary parameters. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Patching
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Area

variable {S Q Ω : Type*} [MetricSpace S] [MetricSpace Q] [CompactSpace S] [CompactSpace Q]
    {T : ℝ} {G : S × Q → S → ℂ} {U : ℝ → Ω → S}

def remainder (G : S × Q → S → ℂ) (U : ℝ → Ω → S) (T : ℝ)
    (u : ℕ → ℕ → Ω → Q) (N : ℕ) (ω : Ω) : ℂ :=
  ∑ j ∈ Finset.range N, correction G U (sample T N j) (sample T N (j+1))
    (U (sample T N j) ω, u N j ω) ω

omit [MetricSpace S] [MetricSpace Q] [CompactSpace S] [CompactSpace Q] in
theorem remainder_bound (ht : 0 ≤ T) (u : ℕ → ℕ → Ω → Q) (N : ℕ) (ω : Ω)
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ j, j < N → ∀ t ∈ Icc (sample T N j) (sample T N (j+1)),
      ‖G (U (sample T N j) ω, u N j ω) (U t ω)‖ ≤ C) :
    ‖remainder G U T u N ω‖ ≤ C * T := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst N; simp [remainder, mul_nonneg hc ht]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ Finset.range N, C * (T / N) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [← grid_dist ht N j, Real.dist_eq]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t hmem
      change t ∈ uIoc (sample T N j) (sample T N (j+1)) at hmem
      rw [uIoc_of_le (sample_mono ht N j)] at hmem
      rw [max_eq_left ((grid_mem ht hj'.le).1.trans hmem.1.le)]
      exact h j hj' t ⟨hmem.1.le, hmem.2⟩
    _ = _ := by simp; field_simp

theorem remainder_zero (ht : 0 ≤ T) (hg : Continuous (Function.uncurry G))
    (hz : ∀ x q, G (x,q) x = 0) (u : ℕ → ℕ → Ω → Q) (ω : Ω)
    (hp : ContinuousOn (fun s => U s ω) (Icc 0 T)) :
    Tendsto (fun N => remainder G U T u N ω) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := ε / (T+1)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hg) c hc
  filter_upwards [mesh_small ht hp hd] with N hN
  rw [dist_zero_right]
  apply lt_of_le_of_lt (remainder_bound ht u N ω hc.le ?_)
  · unfold c; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  · intro j hj t ht'
    let x := U (sample T N j) ω
    let q := u N j ω
    have H := hu (a := ((x,q), U t ω)) (b := ((x,q), x))
      (by simpa [Prod.dist_eq, x] using hN j hj t ht')
    simpa [Function.uncurry, hz, x, q] using H.le

end FlagAreas.Area
