module

public import FlagAreas.Stratonovich.Signs

/-! Uniform convergence of deterministic signed sums controls the sum of squares. -/

open Filter Topology MeasureTheory Set

@[expose] public noncomputable section

namespace FlagAreas.Stratonovich

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

omit [IsFiniteMeasure P] in
theorem integral_avg (n : ℕ) {F : Signs → Ω → ℝ} (hi : ∀ σ, Integrable (F σ) P) :
    Integrable (fun x => avg n (fun σ => F σ x)) P ∧
    (∫ x, avg n (fun σ => F σ x) ∂P) = avg n (fun σ => ∫ x, F σ x ∂P) := by
  induction n generalizing F with
  | zero => exact ⟨hi _,rfl⟩
  | succ n ih =>
    let G (σ : Signs) (x : Ω) :=
      (F (Function.update σ n true) x + F (Function.update σ n false) x)/2
    have H := ih (F := G) fun σ => ((hi _).add (hi _)).div_const _
    refine ⟨H.1,H.2.trans ?_⟩
    rw [avg]
    congr 1; funext σ
    unfold G
    rw [integral_div,integral_add (hi _) (hi _)]

theorem select (n : ℕ) (f : Ω → ℕ → ℝ) (hm : ∀ i, Measurable (fun x => f x i))
    {d : ℝ} (hd : 0 < d) :
    ∃ σ, P.real {x | 4*d^2 ≤ energy (f x) n} ≤
      9 * P.real {x | d ≤ |signed (f x) n σ|} := by
  let A := {x | 4*d^2 ≤ energy (f x) n}
  let B (σ : Signs) := {x | d ≤ |signed (f x) n σ|}
  have ha : MeasurableSet A := measurableSet_le measurable_const
    (Finset.measurable_fun_sum _ fun i _ => (hm i).pow_const _)
  have hb (σ : Signs) : MeasurableSet (B σ) := by
    refine measurableSet_le measurable_const (continuous_abs.measurable.comp (f := fun x => signed (f x) n σ) ?_)
    exact Finset.measurable_fun_sum _ fun i _ => by split <;> first | exact hm i | exact (hm i).neg
  have H := integral_avg n (P := P) (F := fun σ => (B σ).indicator (1 : Ω → ℝ))
    (fun σ => (integrable_const _).indicator (hb σ))
  obtain ⟨σ,hσ⟩ := avg_le n (fun σ => P.real (B σ))
  refine ⟨σ,le_trans ?_ (mul_le_mul_of_nonneg_left hσ (by norm_num))⟩
  simp only [integral_indicator_one (hb _)] at H
  rw [← H.2,← integral_const_mul,← integral_indicator_one ha]
  refine integral_mono ((integrable_const _).indicator ha) (H.1.const_mul 9) fun x => ?_
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    simpa only [large,B,indicator,mem_ofPred_eq,Pi.one_apply] using tail n (f x) d hd hx
  rw [indicator_of_notMem hx]
  have h := avg_mono n (fun _ => 0) (fun σ => (B σ).indicator (1 : Ω → ℝ) x)
    (fun σ => by by_cases h : x ∈ B σ <;> simp [h])
  rw [avg_const] at h
  exact mul_nonneg (by norm_num) h

theorem randomize (l : ℕ → ℕ) (f : ℕ → Ω → ℕ → ℝ)
    (hm : ∀ N i, Measurable (fun x => f N x i))
    (h : ∀ σ : ℕ → Signs, TendstoInMeasure P
      (fun N x => signed (f N x) (l N) (σ N)) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun N x => energy (f N x) (l N)) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε he
  let d := Real.sqrt ε / 2
  have hd : 0 < d := by unfold d; positivity
  choose σ hσ using fun N => select (P := P) (l N) (f N) (hm N) hd
  have H := ((tendstoInMeasure_iff_measureReal_norm.mp (h σ)) d hd).const_mul 9
  simp only [sub_zero,Real.norm_eq_abs,mul_zero] at H
  have h0 (N : ℕ) (x : Ω) : 0 ≤ energy (f N x) (l N) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have E : 4*d^2 = ε := by unfold d; nlinarith [Real.sq_sqrt he.le]
  simp only [sub_zero,Real.norm_eq_abs,abs_of_nonneg (h0 _ _)]
  simp only [E] at hσ
  exact squeeze_zero (fun _ => measureReal_nonneg) hσ H

end FlagAreas.Stratonovich
