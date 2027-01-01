module

public import FlagAreas.Driver.Noise

/-! Ordinary drift integrals on the same deterministic meshes as the stochastic sums. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {X : ℝ → Ω → ℝ} {H : Mat n → ℝ} [IsProbabilityMeasure P]

def left (g : ℝ → ℝ) (M : Mesh T) (N : ℕ) :=
  ∑ j ∈ Finset.range (M.size N), g (M.time N j) * (M.time N (j+1) - M.time N j)

theorem riemann {g : ℝ → ℝ} (hg : Continuous g) (ht : 0 ≤ T) (M : Mesh T) :
    Tendsto (left g M) atTop (𝓝 (∫ t in (0:ℝ)..T, g t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let c := ε / (T+1)
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [M.finish,M.small ht hg.continuousOn hc] with N hN h
  have E := intervalIntegral.sum_integral_adjacent_intervals
    (μ := volume) (a := M.time N) (n := M.size N) (fun _ _ => hg.intervalIntegrable _ _)
  rw [M.start,hN] at E
  rw [← E,dist_eq_norm,left,← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (norm_sum_le _ _)
  calc
    _ ≤ ∑ j ∈ Finset.range (M.size N), c * (M.time N (j+1) - M.time N j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      let a := M.time N j
      let b := M.time N (j+1)
      have hab := M.step ht N j
      have K : g a * (b-a) = ∫ _ in a..b, g a := by
        rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
      rw [K,← intervalIntegral.integral_sub intervalIntegrable_const
        (hg.intervalIntegrable _ _)]
      conv_rhs => rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t hmem
      rw [uIoc_of_le hab] at hmem
      rw [← dist_eq_norm,dist_comm]
      exact (h j (Finset.mem_range.mp hj) t ⟨hmem.1.le,hmem.2⟩).le
    _ < ε := by
      rw [← Finset.mul_sum,Finset.sum_range_sub (M.time N),M.start,hN,sub_zero]
      unfold c
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      linarith

def timeIntegral (g : Frame n → ℝ) (U : ℝ → Ω → Frame n) (T : ℝ) (x : Ω) :=
  ∫ t in (0:ℝ)..T, g (U t x)

theorem drift_limit (p : ContinuousFrame P ℱ U) {g : Frame n → ℝ} (hg : Continuous g)
    (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (fun N x => left (fun t => g (shifted U 0 x t)) M N)
      atTop (timeIntegral g U T) := by
  apply tendstoInMeasure_of_tendsto_ae
  · intro N
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_fun_sum
    intro j hj
    exact (hg.comp_stronglyMeasurable ((shift_meas p le_rfl ht M N (le_refl j)).mono
      (ℱ.le _))).measurable.mul_const _
  filter_upwards [shift_cont 0 p] with x hx
  have h := riemann (hg.comp hx) ht M
  have he : (∫ t in (0:ℝ)..T, (g ∘ shifted U 0 x) t) = timeIntegral g U T x := by
    apply intervalIntegral.integral_congr
    intro t ht'
    rw [uIcc_of_le ht] at ht'
    simp [shift_eval le_rfl ht'.1]
  rw [he] at h
  exact h

end FlagAreas.Driver
