module

public import FlagAreas.Uniqueness.Maximum

/-! Integrating a uniform consistency estimate over an event. -/

open Filter MeasureTheory Topology FlagAreas.Construction
open scoped BigOperators

@[expose] public noncomputable section

namespace FlagAreas.Uniqueness

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype I] {A : Set Ω} {ε : ℝ}

theorem averaged {f : I → Ω → ℝ} {g h : Ω → ℝ}
    (hf : ∀ i, Integrable (f i) P) (hg : Integrable g P) (hh : Integrable h P)
    {k : ℕ} (hε : 0 < ε)
    (hb : ∀ x, |(𝔼 i, f i x) - g x - mesh k * h x| ≤ ε * mesh k) :
    |(𝔼 i, ∫ x in A, f i x ∂P) - (∫ x in A, g x ∂P) -
      mesh k * ∫ x in A, h x ∂P| ≤ ε * mesh k := by
  let R (x : Ω) := (𝔼 i, f i x) - g x - mesh k * h x
  have he : (∫ x in A, R x ∂P) = (𝔼 i, ∫ x in A, f i x ∂P) - (∫ x in A, g x ∂P) -
      mesh k * ∫ x in A, h x ∂P := by
    have hi : ∀ i ∈ Finset.univ, Integrable (f i) (P.restrict A) :=
      fun i _ => (hf i).restrict
    have hu := (integrable_finsetSum _ hi).div_const (Fintype.card I : ℝ)
    simp only [R, Fintype.expect_eq_sum_div_card]
    have hd : Integrable (fun x => (∑ i, f i x) / (Fintype.card I : ℝ) - g x) (P.restrict A) := hu.sub hg.restrict
    rw [integral_sub hd (hh.restrict.const_mul _),
      integral_sub hu hg.restrict, integral_const_mul, integral_div, integral_finsetSum _ hi]
  rw [← he, ← Real.norm_eq_abs]
  have hu : (P.restrict A).real Set.univ ≤ 1 := by
    simp [Measure.real, ENNReal.toReal_le_of_le_ofReal, prob_le_one]
  exact (norm_integral_le_of_norm_le_const
    (ae_of_all _ fun x => show ‖R x‖ ≤ ε * mesh k from hb x)).trans
    (mul_le_of_le_one_right (mul_pos hε (mesh_pos k)).le hu)

end FlagAreas.Uniqueness
