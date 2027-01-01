module

public import FlagAreas.Change.Evolution

/-! Recovering transition probabilities from conditional moments. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Gaussian
open FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Patching
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Change

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t T : ℝ} {Y : ℝ → Ω → Coord n}
    {u x : Coord n} {B : Cov n} {E : Set Ω} {k : Index n}

open Dirichlet Spectral
variable {μ : Measure (Coord n)} {X : Ω → Coord n}

section
variable [IsFiniteMeasure P]

theorem of_moments (ref : Reference μ) (hn : 2 ≤ n) (hm : Measurable X)
    (hx : ∀ᵐ ω ∂P, inside (X ω)) {Z : Ω → Coord n} (hz : Measurable Z)
    (hs : ∀ᵐ ω ∂P, Simplex (Z ω)) (ht : s < t)
    (he : ∀ k, (∫ ω, (power k (Z ω):ℂ) ∂P) = evolve μ u P X s k t)
    {A : Set (Coord n)} (ha : MeasurableSet A) :
    P.real (Z ⁻¹' A) = ∫ ω, ∫ y in A, transition u (X ω) y (t-s) ∂law u μ ∂P := by
  have hn' : 0 < n := by omega
  have := ref.probability u hn'
  let Q := law u μ
  let D (z : Ω × Coord n) := transition u (X z.1) z.2 (t-s)
  have hy : ∀ᵐ z ∂P.prod Q, Simplex z.2 :=
    Measure.quasiMeasurePreserving_snd.ae ((ref.law_inside u).mono fun _ h => h.simplex)
  have hi : Integrable D (P.prod Q) := by
    obtain ⟨C,hC⟩ := (compact_simplex.prod compact_simplex).exists_bound_of_continuousOn
      (trans_cont hn' u (sub_pos.mpr ht))
    refine (integrable_const C).mono' ((trans_meas hn' u _).comp
      ((hm.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,hy] with z h g
    exact hC (X z.1,z.2) ⟨h.simplex,g⟩
  let W (z : Ω × Coord n) := (D z:ℂ)
  have hw : Integrable W (P.prod Q) := hi.ofReal
  have h₁ := weighted_functional hz hs (integrable_const (1:ℂ))
  have h₂ := weighted_functional measurable_snd hy hw
  have hp (k : Index n) : weighted P Z (fun _ => 1) (power k) =
      weighted (P.prod Q) Prod.snd W (power k) := by
    have hc : Continuous (power k) := by unfold power; fun_prop
    have H : Integrable (fun z : Ω × Coord n => W z * ↑(power k z.2)) (P.prod Q) := by
      refine hw.norm.mono' (hw.aestronglyMeasurable.mul
        (hc.measurable.comp measurable_snd).complex_ofReal.aestronglyMeasurable) ?_
      filter_upwards [hy] with z h
      rw [norm_mul,Complex.norm_real (power k z.2),Real.norm_of_nonneg (power_bound _ k h).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (power_bound _ k h).2
    simp only [weighted,one_mul]
    rw [he k,integral_prod _ H]
    simp only [evolve,flow,ite_eq_left (sub_pos.mpr ht),W,D,Q,← Complex.ofReal_mul,
      integral_complex_ofReal]
  have H := h₁.ext_event h₂ hp ha
  rw [weighted_event hz ha,weighted_event measurable_snd ha,
    ← integral_indicator (measurable_snd ha),integral_prod _ (hw.indicator (measurable_snd ha))] at H
  have hf (ω : Ω) : (∫ y, (Prod.snd ⁻¹' A).indicator W (ω,y) ∂Q) =
      ↑(∫ y in A, transition u (X ω) y (t-s) ∂law u μ) := by
    rw [← integral_complex_ofReal,← integral_indicator ha]
    rfl
  simp_rw [hf] at H
  simpa [integral_complex_ofReal] using H

end

namespace Model

variable [IsProbabilityMeasure P] (p : Model P ℱ Y B u x)
include p

omit [IsProbabilityMeasure P] in
theorem interior (hs : 0 ≤ s) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂tilted P B u x Y T, inside (Y s ω) := by
  apply (p.equivalent hT).1.ae_le
  filter_upwards [p.paths,p.simplex] with ω hw hv
  exact ⟨fun i => ((hw.2.2 s hs).2 i).1,(hv s hs).2⟩

theorem conditional_moments (ref : Reference μ) (hn : 2 ≤ n) (hs : 0 ≤ s)
    (he : MeasurableSet[ℱ s.toNNReal] E) (hst : s ≤ t) (ht : t ≤ T) (k : Index n) :
    (∫ ω in E, (power k (Y t ω):ℂ) ∂tilted P B u x Y T) =
      evolve μ u ((tilted P B u x Y T).restrict E) (Y s) s k t := by
  have hT := (hs.trans hst).trans ht
  have := p.probability hT
  have hm := (p.radial s hs).mono (ℱ.le _) le_rfl
  have hx := ae_restrict_of_ae (s := E) (p.interior hs hT)
  rw [p.shifted hs he hst ht k]
  refine compare_after (u := u) (fun l => p.transformed_cont E l hs)
    (evolve_cont ref hn hm hx u s) (fun _ hr => p.transformed_deriv hs he hr)
    (fun _ hr => evolve_deriv ref hn hm hx u hr) ?_ hst k
  intro l
  rw [← p.shifted hs he le_rfl (hst.trans ht) l]
  simp only [evolve,sub_self,flow_start]

/-- On every past event, the next state has the shifted Jacobi transition law. -/
theorem markov (ref : Reference μ) (hn : 2 ≤ n) (hs : 0 ≤ s)
    (he : MeasurableSet[ℱ s.toNNReal] E) (hst : s < t) (ht : t ≤ T)
    {A : Set (Coord n)} (ha : MeasurableSet A) :
    (tilted P B u x Y T).real (E ∩ (Y t ⁻¹' A)) =
      ∫ ω in E, ∫ y in A, transition u (Y s ω) y (t-s) ∂law u μ ∂tilted P B u x Y T := by
  have ht' := hs.trans hst.le
  have hT := ht'.trans ht
  have := p.probability hT
  have hm := (p.radial t ht').mono (ℱ.le _) le_rfl
  have H := of_moments ref hn ((p.radial s hs).mono (ℱ.le _) le_rfl)
    (ae_restrict_of_ae (p.interior hs hT)) hm
    (ae_restrict_of_ae ((p.interior ht' hT).mono fun _ h => h.simplex)) hst
    (p.conditional_moments ref hn hs he hst.le ht) ha
  rwa [measureReal_def,Measure.restrict_apply (hm ha),inter_comm] at H

end Model

end FlagAreas.Change
