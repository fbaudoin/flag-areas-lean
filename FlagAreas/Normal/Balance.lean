module

public import FlagAreas.Normal.Inverse

/-! Detailed balance for quotient volume and reversibility of stationary pairs. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 k}
    {V' : ℝ → Γ → Frame n} {s t u : ℝ} {A : Set Ω} {g : FullFlag n → ℂ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

variable {E D : Set (FullFlag n)}

theorem exchange (V : Frame n) (he : MeasurableSet E) (hd : MeasurableSet D) :
    volume n (act V ⁻¹' D ∩ E) = volume n (act V⁻¹ ⁻¹' E ∩ D) := by
  have H := Measure.map_apply (μ := volume n) (act_meas V) ((act_meas V⁻¹ he).inter hd)
  rw [volume_act] at H
  rw [H]
  congr 1
  ext W
  simp only [mem_preimage,mem_inter_iff,act_inv,and_comm]

theorem balance_integral (ν : Measure (Frame n)) [IsProbabilityMeasure ν]
    (_he : MeasurableSet E) (hd : MeasurableSet D) :
    evolve ((volume n).restrict E) ν D =
      ∫⁻ V, volume n (act V ⁻¹' D ∩ E) ∂ν := by
  rw [evolve,Measure.map_apply (action_meas n) hd,Measure.prod_apply_symm (action_meas n hd)]
  exact lintegral_congr fun V => Measure.restrict_apply (act_meas V hd)

theorem detailed_balance [NeZero n] (q : ContinuousFrame Q 𝒢 V')
    (hq : MatrixProblem direction Q 𝒢 V') (hi : ∀ᵐ y ∂Q, V' 0 y = 1) (ht : 0 ≤ t)
    (he : MeasurableSet E) (hd : MeasurableSet D) :
    evolve ((volume n).restrict E) (Q.map (V' t)) D =
    evolve ((volume n).restrict D) (Q.map (V' t)) E := by
  have hm := observed q ht
  have hm' := observed (inverse_cont q) ht
  have : IsProbabilityMeasure (Q.map (V' t)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Q.map (inversePath V' t)) :=
    (Measure.isProbabilityMeasure_map_iff hm'.aemeasurable).mpr inferInstance
  have M {S T : Set (FullFlag n)} (hs : MeasurableSet S) (ht : MeasurableSet T) :
      Measurable (fun V : Frame n => volume n (act V ⁻¹' T ∩ S)) := by
    have H := ((action_meas n ht).inter (measurable_fst hs))
    exact measurable_measure_prodMk_right (μ := volume n) H
  rw [balance_integral _ he hd,lintegral_map (M he hd) hm,← inverse_law q hq hi ht,
    balance_integral _ hd he,lintegral_map (M hd he) hm']
  exact lintegral_congr fun y => exchange (V' t y) he hd

theorem Diffusion.rectangle (p : Diffusion P ℱ X) (q : ContinuousFrame Q 𝒢 V')
    (hq : MatrixProblem direction Q 𝒢 V') (hi : ∀ᵐ y ∂Q, V' 0 y = 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (he : MeasurableSet E) (hd : MeasurableSet D) :
    P (X (s+t) ⁻¹' D ∩ X s ⁻¹' E) =
      evolve ((P.map (X s)).restrict E) (Q.map (V' t)) D := by
  have ha : MeasurableSet[ℱ s.toNNReal] (X s ⁻¹' E) := by
    have H := p.adapted s.toNNReal
    rw [Real.coe_toNNReal _ hs] at H
    exact H he
  rw [← Measure.restrict_apply (p.observed (add_nonneg hs ht) hd),
    ← Measure.map_apply (p.observed (add_nonneg hs ht)) hd,
    p.transition q hq hi hs ha (le_add_of_nonneg_right ht),
    add_sub_cancel_left,Measure.restrict_map (p.observed hs) he]

theorem Diffusion.reversible [NeZero n] (p : Diffusion P ℱ X) (h : P.map (X 0) = volume n)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    P.map (fun x => (X s x,X (s+t) x)) = P.map (fun x => (X (s+t) x,X s x)) := by
  obtain ⟨Q,V,q,hi,hq⟩ := Construction.matrix_solution (1 : Frame n) direction_skew
  have hm := p.observed hs
  have hn := p.observed (add_nonneg hs ht)
  apply Measure.ext_prod
  intro E D he hd
  rw [Measure.map_apply (hm.prodMk hn) (he.prod hd),Measure.map_apply (hn.prodMk hm) (he.prod hd)]
  change P (X s ⁻¹' E ∩ X (s+t) ⁻¹' D) = P (X (s+t) ⁻¹' E ∩ X s ⁻¹' D)
  rw [inter_comm,p.rectangle q hq hi hs ht he hd,p.rectangle q hq hi hs ht hd he,p.stationary h hs]
  exact detailed_balance q hq hi ht he hd

end FlagAreas.Normal
