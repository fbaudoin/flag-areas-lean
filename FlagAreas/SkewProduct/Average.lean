module

public import FlagAreas.SkewProduct.Diagonal

/-! Event derivatives under an independent product measure. -/

open FlagAreas.Berger FlagAreas.Construction
open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.SkewProduct

variable {n : ℕ}


variable {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 m} {𝒢 : Filtration ℝ≥0 k} {A : Set (Ω × Γ)}
    {s t : ℝ} {U : ℝ → Ω → Frame n} {V : ℝ → Γ → Frame 1}
    {S : Finset (Fin n)} {i : Fin n} {F : Mat n → ℂ}

def sectionMean (P : Measure Ω) (A : Set (Ω × Γ)) (f : Ω × Γ → ℂ) (y : Γ) :=
  ∫ x in {x | (x,y) ∈ A}, f (x,y) ∂P

omit [IsProbabilityMeasure P] in
theorem section_formula (ha : MeasurableSet A) (f : Ω × Γ → ℂ) :
    sectionMean P A f = fun y => ∫ x, A.indicator f (x,y) ∂P := by
  funext y
  unfold sectionMean
  rw [← integral_indicator (show MeasurableSet {x | (x,y) ∈ A} from
    (measurable_id.prodMk measurable_const) ha)]
  rfl

theorem section_integral (ha : MeasurableSet A) {f : Ω × Γ → ℂ} (hi : Integrable f (P.prod Q)) :
    (∫ z in A, f z ∂P.prod Q) = ∫ y, sectionMean P A f y ∂Q := by
  rw [← integral_indicator ha,integral_prod_symm _ (hi.indicator ha),section_formula ha]

theorem section_deriv {f g : ℝ → Ω × Γ → ℂ} (ha : MeasurableSet A) (ht : s < t)
    (hf : ∀ r, s < r → Integrable (f r) (P.prod Q))
    (hg : ∀ r, s < r → Integrable (g r) (P.prod Q))
    (hb : ∃ C : ℝ, ∀ r, s < r → ∀ z, ‖g r z‖ ≤ C)
    (hd : ∀ y r, s < r → HasDerivAt (fun u => sectionMean P A (f u) y)
      (sectionMean P A (g r) y) r) :
    HasDerivAt (fun r => ∫ z in A, f r z ∂P.prod Q) (∫ z in A, g t z ∂P.prod Q) t := by
  have H (F : Ω × Γ → ℂ) (h : Integrable F (P.prod Q)) :
      Integrable (sectionMean P A F) Q := by
    rw [section_formula ha]
    exact (h.indicator ha).integral_prod_right
  obtain ⟨C,hC⟩ := hb
  have K (r : ℝ) (hr : s < r) (y : Γ) : ‖sectionMean P A (g r) y‖ ≤ max C 0 := by
    apply (norm_setIntegral_le_of_norm_le_const (C := max C 0) (measure_lt_top P _)
      (fun x _ => (hC r hr (x,y)).trans (le_max_left _ _))).trans
    exact mul_le_of_le_one_right (le_max_right _ _) (by simp)
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u => sectionMean P A (f u)) (F' := fun u => sectionMean P A (g u))
    (bound := fun _ => max C 0) (Ioi_mem_nhds ht)
    ((eventually_gt_nhds ht).mono fun u hu => (H _ (hf u hu)).aestronglyMeasurable)
    (H _ (hf t ht)) (H _ (hg t ht)).aestronglyMeasurable
    (Eventually.of_forall fun y r hr => K r hr y) (integrable_const _)
    (Eventually.of_forall hd)
  rw [section_integral ha (hg t ht)]
  exact he.2.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun u hu =>
    section_integral ha (hf u hu))

theorem swap_set (ha : MeasurableSet A) (f : Ω × Γ → ℂ) :
    (∫ z in Prod.swap ⁻¹' A, f z.swap ∂Q.prod P) = ∫ z in A, f z ∂P.prod Q := by
  rw [← integral_indicator (measurable_swap ha),← integral_indicator ha]
  exact integral_prod_swap (A.indicator f)

theorem other_deriv {f g : ℝ → Ω × Γ → ℂ} (ha : MeasurableSet A) (ht : s < t)
    (hf : ∀ r, s < r → Integrable (f r) (P.prod Q))
    (hg : ∀ r, s < r → Integrable (g r) (P.prod Q))
    (hb : ∃ C : ℝ, ∀ r, s < r → ∀ z, ‖g r z‖ ≤ C)
    (hd : ∀ x r, s < r → HasDerivAt (fun u => ∫ y in {y | (x,y) ∈ A}, f u (x,y) ∂Q)
      (∫ y in {y | (x,y) ∈ A}, g r (x,y) ∂Q) r) :
    HasDerivAt (fun r => ∫ z in A, f r z ∂P.prod Q) (∫ z in A, g t z ∂P.prod Q) t := by
  obtain ⟨C,hC⟩ := hb
  have H := section_deriv (P := Q) (Q := P) (f := fun u z => f u z.swap)
    (g := fun u z => g u z.swap) (measurable_swap ha) ht (fun r hr => (hf r hr).swap)
    (fun r hr => (hg r hr).swap) ⟨C,fun r hr z => hC r hr z.swap⟩ hd
  simp_rw [swap_set ha] at H
  exact H

end FlagAreas.SkewProduct
