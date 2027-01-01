module

public import FlagAreas.Lamperti.Fair

/-! A square-root integrable envelope from the countable maximal inequality. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Clock
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Lamperti

open FlagAreas.Euclidean
open scoped ComplexConjugate

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}
    {r t s a : ℝ} {z : Row n} {G : Ω → Pinned.Path n}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Row n} {U : Set Ω} {V : Set Γ}
    {L : Form n} {i j : ℕ}

theorem majorant {F : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (F i))
    (hf : ∀ i, Integrable (F i) P) (hp : ∀ i x, 0 ≤ F i x)
    (hs : Summable (fun i => ∫ x, F i x ∂P)) :
    ∃ D, Integrable D P ∧ ∀ᵐ x ∂P, 1 ≤ D x ∧ ∀ i, F i x ≤ D x := by
  let G (i : ℕ) (x : Ω) := ENNReal.ofReal (F i x)
  let H (x : Ω) := ∑' i, G i x
  have hg (i) : Measurable (G i) := (hm i).ennreal_ofReal
  have hh : Measurable H := Measurable.tsum hg
  have hi : ∫⁻ x, H x ∂P ≠ ⊤ := by
    unfold H
    rw [lintegral_tsum (fun i => (hg i).aemeasurable)]
    have he (i) : ∫⁻ x, G i x ∂P = ENNReal.ofReal (∫ x, F i x ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (hf i) (.of_forall (hp i))).symm
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hp i)) hs]
    exact ENNReal.ofReal_ne_top
  refine ⟨fun x => 1 + (H x).toReal,(integrable_const 1).add
    (integrable_toReal_of_lintegral_ne_top hh.aemeasurable hi),?_⟩
  filter_upwards [ae_lt_top hh hi] with x hx
  refine ⟨le_add_of_nonneg_right ENNReal.toReal_nonneg,fun i => ?_⟩
  have H' := ENNReal.toReal_mono hx.ne (le_tsum (fun j => G j x) i)
  simp only [G,ENNReal.toReal_ofReal (hp i x)] at H'
  exact H'.trans (le_add_of_nonneg_left zero_le_one)

theorem maximal_envelope {M : ℝ≥0 → Ω → ℝ} (h : Martingale M ℱ P)
    (T : ℝ≥0) (ht : ∀ᵐ x ∂P, 0 ≤ M T x) (u : ℕ → ℝ≥0) (hu : ∀ j, u j ≤ T)
    {C : ℝ} (hc : 0 < C) :
    ∃ D, Integrable D P ∧ ∀ᵐ x ∂P, ∀ j, √(C * M (u j) x) ≤ D x := by
  let A (i : ℕ) := ⋃ j, {x | ((2:ℝ)^i)^2 / C ≤ M (u j) x}
  have hm (i) : MeasurableSet (A i) := MeasurableSet.iUnion fun j =>
    measurableSet_le measurable_const (((h.stronglyMeasurable _).mono (ℱ.le _)).measurable)
  let F (i : ℕ) := (A i).indicator (fun _ => (2:ℝ)^(i+1))
  have hf (i) : Integrable (F i) P := (integrable_const _).indicator (hm i)
  have hp (i) (x) : 0 ≤ F i x := indicator_nonneg (fun _ _ => by positivity) _
  have hs : Summable (fun i => ∫ x, F i x ∂P) := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg (hp i)) ?_
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right
        (2*C*(∫ x, M T x ∂P)))
    intro i
    have H := maximal_countable h (((2:ℝ)^i)^2/C) T ht u hu
    change _ * P.real (A i) ≤ _ at H
    rw [show (∫ x, F i x ∂P) = P.real (A i) * 2^(i+1) by
      unfold F;rw [integral_indicator (hm i),setIntegral_const,smul_eq_mul]]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H
      (show 0 ≤ 2*C by positivity)) (by positivity : 0 ≤ (1/2:ℝ)^i))
    rw [one_div,inv_pow,pow_succ]
    exact le_of_eq (by field_simp)
  obtain ⟨D,hD,H⟩ := majorant (fun i => measurable_const.indicator (hm i)) hf hp hs
  refine ⟨D,hD,?_⟩
  filter_upwards [H] with x hx j
  rcases le_or_gt 1 (√(C * M (u j) x)) with h1|h1
  · obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near h1 (show (1:ℝ) < 2 by norm_num)
    have ha : x ∈ A i := mem_iUnion.mpr ⟨j,(div_le_iff₀' hc).mpr
      ((Real.le_sqrt' (by positivity)).mp hi)⟩
    have HH := hx.2 i
    rw [indicator_of_mem ha] at HH
    exact hi'.le.trans HH
  exact h1.le.trans hx.1

end FlagAreas.Lamperti
