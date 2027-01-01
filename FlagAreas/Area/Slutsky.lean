module

public import FlagAreas.Area.Main
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Passing from a coordinatewise small error to the joint weak limit. -/

open Filter Topology MeasureTheory Set

@[expose] public noncomputable section

namespace FlagAreas.Area

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

theorem small_vector {P : Measure Ω} [IsFiniteMeasure P] {Z : ℝ → Ω → State n}
    (h : ∀ j, TendstoInMeasure P (fun t ω => Z t ω j) atTop (fun _ => 0)) :
    TendstoInMeasure P Z atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  simp only [Pi.zero_apply, sub_zero]
  let d := ε / (n+1 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  let A (t : ℝ) (j : Fin n) := {ω | d ≤ ‖Z t ω j‖}
  have L (j : Fin n) : Tendsto (fun t => P.real (A t j)) atTop (𝓝 0) := by
    simpa only [sub_zero] using tendstoInMeasure_iff_measureReal_norm.mp (h j) d hd
  have K := tendsto_finsetSum Finset.univ (fun j _ => L j)
  rw [Finset.sum_const_zero] at K
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun t => ?_) K
  refine (measureReal_mono ?_).trans (measureReal_iUnion_fintype_le (A t))
  intro ω hω
  by_contra hb
  have H (j : Fin n) : ‖Z t ω j‖ ≤ d :=
    (not_le.mp (fun h => hb (mem_iUnion.mpr ⟨j,h⟩))).le
  have he : ‖Z t ω‖ < ε := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hε]
    calc
      _ ≤ ∑ _j : Fin n, d^2 := Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (H j) 2
      _ = n * d^2 := by simp
      _ < ε^2 := by
        unfold d
        rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith [mul_pos (sq_pos_of_pos hε)
          (show 0 < (n+1 : ℝ)^2 - n by nlinarith [Nat.cast_nonneg (α := ℝ) n])]
  exact he.not_ge hω

theorem transfer_limit (P : ProbabilityMeasure Ω) {X Y : ℝ → Ω → State n}
    (hm : ∀ t, Measurable (X t)) (hy : ∀ t, 0 ≤ t → AEMeasurable (Y t) P)
    (hl : Tendsto (fun t => P.map (X t)) atTop (𝓝 (limitLaw n)))
    (hs : ∀ j, TendstoInMeasure (P : Measure Ω)
      (fun t ω => Y t ω j - X t ω j) atTop (fun _ => 0)) :
    Tendsto (fun t => P.map (Y t)) atTop (𝓝 (limitLaw n)) := by
  let W (t : ℝ) := Y (max t 0)
  have he : W =ᶠ[atTop] Y :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht => by simp [W, max_eq_left ht]
  have heq : ((limitLaw n : Measure (State n)).map id).toProbabilityMeasure = limitLaw n :=
    Subtype.ext Measure.map_id
  have hl' : TendstoInDistribution X atTop id (fun _ => (P : Measure Ω))
      (limitLaw n : Measure (State n)) := by
    refine ⟨fun t => (hm t).aemeasurable, aemeasurable_id, ?_⟩
    rw [heq]
    exact hl
  have hd : TendstoInMeasure (P : Measure Ω) (W - X) atTop 0 := by
    refine (small_vector (Z := Y - X) hs).congr' ?_ EventuallyEq.rfl
    filter_upwards [he] with t ht
    rw [Pi.sub_apply, Pi.sub_apply, ht]
  have H := (tendstoInDistribution_of_tendstoInMeasure_sub W id hl' hd
    (fun t => hy _ (le_max_right t 0))).tendsto
  rw [heq] at H
  refine Tendsto.congr' ?_ H
  filter_upwards [he] with t ht
  rw [ht]
  rfl

end FlagAreas.Area
