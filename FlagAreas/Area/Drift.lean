module

public import FlagAreas.Area.Mesh

/-! Sums of integrated errors vanish when their continuous drift
vanishes on the diagonal, uniformly over compact auxiliary parameters. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Patching
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Area

variable {S Q Ω : Type*} [MetricSpace S] [MetricSpace Q] [CompactSpace S] [CompactSpace Q]
    {T : ℝ} {G : S × Q → S → ℂ} {U : ℝ → Ω → S}

def remainder (G : S × Q → S → ℂ) (U : ℝ → Ω → S) {T : ℝ} (M : Mesh T)
    (u : ℕ → ℕ → Ω → Q) (N : ℕ) (ω : Ω) : ℂ :=
  ∑ j ∈ Finset.range (M.size N), correction G U (M.time N j) (M.time N (j+1))
    (U (M.time N j) ω, u N j ω) ω

omit [MetricSpace S] [MetricSpace Q] [CompactSpace S] [CompactSpace Q] in
theorem remainder_bound (M : Mesh T) (ht : 0 ≤ T) (u : ℕ → ℕ → Ω → Q) (N : ℕ) (ω : Ω)
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ j, j < M.size N → ∀ t ∈ Icc (M.time N j) (M.time N (j+1)),
      ‖G (U (M.time N j) ω, u N j ω) (U t ω)‖ ≤ C) :
    ‖remainder G U M u N ω‖ ≤ C * T := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (M.size N), C * (M.time N (j+1) - M.time N j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [← abs_of_nonneg (sub_nonneg.mpr (M.step ht N j))]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t hmem
      change t ∈ uIoc (M.time N j) (M.time N (j+1)) at hmem
      rw [uIoc_of_le (M.step ht N j)] at hmem
      rw [max_eq_left ((M.mem ht hj'.le).1.trans hmem.1.le)]
      exact h j hj' t ⟨hmem.1.le, hmem.2⟩
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (M.time N), M.start, sub_zero]
      exact mul_le_mul_of_nonneg_left (M.bound ht N) hc

theorem remainder_zero (M : Mesh T) (ht : 0 ≤ T) (hg : Continuous (Function.uncurry G))
    (hz : ∀ x q, G (x,q) x = 0) (u : ℕ → ℕ → Ω → Q) (ω : Ω)
    (hp : ContinuousOn (fun s => U s ω) (Icc 0 T)) :
    Tendsto (fun N => remainder G U M u N ω) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := ε / (T+1)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hg) c hc
  filter_upwards [M.small ht hp hd] with N hN
  rw [dist_zero_right]
  apply lt_of_le_of_lt (remainder_bound M ht u N ω hc.le ?_)
  · unfold c; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  · intro j hj t ht'
    let x := U (M.time N j) ω
    let q := u N j ω
    have H := hu (a := ((x,q), U t ω)) (b := ((x,q), x))
      (by simpa [Prod.dist_eq, x] using hN j hj t ht')
    simpa [Function.uncurry, hz, x, q] using H.le

end FlagAreas.Area
