module

public import FlagAreas.Girsanov.Primitive

/-! Left-endpoint sums against a continuous finite-variation drift. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Girsanov

open Driver Rotate ProbabilityTheory

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {R : ℝ → Ω → Rotate.Vector n} {u : Rotate.Vector n}

theorem integrable_on {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) (ha : 0 ≤ s) (hb : s ≤ t) :
    IntervalIntegrable g volume s t :=
  (hg.mono (show Set.uIcc s t ⊆ Ici 0 by rw [uIcc_of_le hb]; exact fun _ h => ha.trans h.1)).intervalIntegrable

theorem weighted_integral {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (ht : 0 ≤ T) (M : Mesh T) :
    Tendsto (fun N => ∑ j ∈ Finset.range (M.size N),
      f (M.time N j) * ∫ v in M.time N j..M.time N (j+1), g v)
      atTop (𝓝 (∫ v in (0:ℝ)..T, f v * g v)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 T) (hg.mono Icc_subset_Ici_self)
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl,ht⟩)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let c := ε / (T+1)
  have hcp : 0 < c := by unfold c; positivity
  have hd : 0 < c / (C+1) := by positivity
  filter_upwards [M.finish,M.small ht (hf.mono Icc_subset_Ici_self) hd] with N hN h
  have hi (j : ℕ) := integrable_on (g := fun x => f x * g x) (hf.mul hg) (M.nonneg ht N j) (M.step ht N j)
  have E := intervalIntegral.sum_integral_adjacent_intervals
    (μ := volume) (a := M.time N) (n := M.size N) (fun j _ => hi j)
  rw [M.start,hN] at E
  rw [← E,dist_eq_norm,← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (norm_sum_le _ _)
  calc
    _ ≤ ∑ j ∈ Finset.range (M.size N), c * (M.time N (j+1) - M.time N j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hab := M.step ht N j
      have ha := M.nonneg ht N j
      have hj' := Finset.mem_range.mp hj
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((integrable_on hg ha hab).const_mul _) (hi j)]
      conv_rhs => rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t hmem
      rw [uIoc_of_le hab] at hmem
      rw [← sub_mul,norm_mul,← dist_eq_norm,dist_comm]
      have hB := hC t ⟨ha.trans hmem.1.le,hmem.2.trans (M.mem ht hj').2⟩
      exact le_trans (mul_le_mul_of_nonneg_left (hB.trans (by linarith : C ≤ C+1)) dist_nonneg)
        ((lt_div_iff₀ (by positivity : 0 < C+1)).mp (h j hj' t ⟨hmem.1.le,hmem.2⟩)).le
    _ < ε := by
      rw [← Finset.mul_sum,Finset.sum_range_sub (M.time N),M.start,hN,sub_zero]
      unfold c
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      linarith

end FlagAreas.Girsanov
