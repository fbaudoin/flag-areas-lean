module

public import FlagAreas.Girsanov.Gaussian

/-! Conditional exponential tilting for unbounded predictable coefficients. -/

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

theorem predict (b : Brownian P ℱ B c) (hs : 0 ≤ s) (ht : s ≤ t)
    {Y : Ω → Rotate.Vector n} {Z : Ω → ℂ}
    (hy : Measurable[ℱ s.toNNReal] Y) (hz : Measurable[ℱ s.toNNReal] Z)
    (hi : Integrable Z P) (u : Rotate.Vector n) :
    let W := fun x => Z x * factor c (t-s) u (Y x) (Driver.delta B s t x)
    Integrable W P ∧ (∫ x, W x ∂P) =
      (∫ x, Z x ∂P) * ↑(Real.exp (-Rotate.rate c u * (t-s))) := by
  let L (x : Ω) := (Z x,Y x)
  let f (z : (ℂ × Rotate.Vector n) × Rotate.Vector n) :=
    z.1.1 * factor c (t-s).toNNReal u z.1.2 z.2
  have hc : Continuous f := by unfold f factor wave dot Rotate.rate cov; fun_prop
  have hl : Measurable[ℱ s.toNNReal] L := by
    let _ := ℱ s.toNNReal
    exact hz.prodMk hy
  have hm := hl.mono (ℱ.le _) le_rfl
  have hd := (delta_meas b hs ht).mono (ℱ.le _) le_rfl
  have hf : Integrable f ((P.map L).prod (gaussian c (t-s).toNNReal)) := by
    apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
    refine ⟨.of_forall fun z => (factor_int c (t-s).toNNReal u z.2).const_mul z.1,?_⟩
    simp only [f,norm_mul,integral_const_mul,norm_integral,mul_one]
    exact (integrable_map_measure (show AEStronglyMeasurable (fun z : ℂ × Rotate.Vector n => ‖z.1‖) (P.map L) by fun_prop) hm.aemeasurable).mpr hi.norm
  have hmap := Rotate.split b hs ht hl
  have he : (fun x => Z x * factor c (t-s) u (Y x) (Driver.delta B s t x)) =
      f ∘ (fun x => (L x,Driver.delta B s t x)) := by
    funext x
    simp [f,L,Real.coe_toNNReal _ (sub_nonneg.mpr ht)]
  dsimp only
  rw [he]
  constructor
  · rw [← hmap] at hf
    exact (integrable_map_measure hc.aestronglyMeasurable (hm.prodMk hd).aemeasurable).mp hf
  change (∫ x, f (L x,Driver.delta B s t x) ∂P) = _
  rw [← integral_map (hm.prodMk hd).aemeasurable hc.aestronglyMeasurable,hmap,integral_prod _ hf,
    integral_map hm.aemeasurable hf.integral_prod_left.aestronglyMeasurable,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  simp only [f,L,integral_const_mul,factor_integral ]
  simp only [Real.coe_toNNReal _ (sub_nonneg.mpr ht)]

end FlagAreas.Girsanov
