module

public import FlagAreas.Doob.Evolution

/-! Markov identity under restriction to any event in the past filtration. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Doob

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {Z : ℝ → Ω → Row n} {A : Set Ω}

theorem propagate (hn : 2 ≤ n) (hb : b ≠ 0) (p : MomentProblem b P ℱ Z)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : MeasurableSet[ℱ s.toNNReal] A)
    (hz : ∀ᵐ ω ∂P, Z s ω ∈ regularSphere n) :
    (P.restrict A).map (Z (s+t)) = stepKernel hn b t ∘ₘ ((P.restrict A).map (Z s)) := by
  let μ := (P.restrict A).map (Z s)
  have hμ : ∀ᵐ w ∂μ, w ∈ regularSphere n :=
    (ae_map_iff (p.meas hs).aemeasurable regular_meas).mpr (ae_restrict_of_ae hz)
  have := markov hn hb t
  have H : ∀ᵐ w ∂(stepKernel hn b t ∘ₘ μ), OnSphere w :=
    Measure.ae_comp_of_ae_ae sphere_compact.isClosed.measurableSet
      (hμ.mono fun _ hw => (support hn hb ht hw).mono fun _ hv => hv.2)
  apply sphere_ext (p.support (add_nonneg hs ht) A) H
  intro L i j
  have hm (i j : ℕ) := (test_smooth L i j).continuous
  have hi (i j : ℕ) : Berger.moment P Z A L i j s = ∫ z, mean L b s z i j s ∂μ := by
    refine (integral_map (p.meas hs).aemeasurable
      (hm i j).measurable.aestronglyMeasurable).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [hμ] with z hz'
    simp [mean,hz',transition]
  have h := (p.evolve s hs A ha L).unique (average hn hb L s μ) hi i j (le_add_of_nonneg_right ht)
  rw [integral_map (p.meas (add_nonneg hs ht)).aemeasurable
    (hm i j).measurable.aestronglyMeasurable]
  refine h.trans ?_
  have hi' := sphere_int H (hm i j)
  rw [Measure.comp_eq_comp_const_apply] at hi' ⊢
  rw [Kernel.integral_comp hi',Kernel.const_apply]
  apply integral_congr_ae
  filter_upwards [hμ] with z hz'
  rw [mean,ite_eq_left hz',add_sub_cancel_left]
  rfl


def history (s : ℝ) (γ : Pinned.Path n) (u : ℝ≥0) := position (min s u) γ

theorem history_meas (s : ℝ) : Measurable (history (n := n) s) :=
  Measurable.of_eval fun _ => pos_meas _

theorem path_markov [IsProbabilityMeasure R] (hn : 2 ≤ n) (hb : b ≠ 0)
    (p : Source b z R) (hs : 0 ≤ s) (ht : 0 ≤ t)
    {E : Set (ℝ≥0 → Row n)} (hE : MeasurableSet E) :
    (R.restrict (history s ⁻¹' E)).map (position (s+t)) =
      stepKernel hn b t ∘ₘ ((R.restrict (history s ⁻¹' E)).map (position s)) := by
  obtain ⟨P,ℱ,Z,G,q,hm,he,hg⟩ := p.diffusion
  let F := fun ω (u : ℝ≥0) => Z (min s u) ω
  have hf : Measurable[ℱ s.toNNReal] F := by
    have ho := q.observed
    let _ := ℱ s.toNNReal
    exact Measurable.of_eval fun u => (ho _ (le_min hs u.val_nonneg)).mono
      (ℱ.mono (Real.toNNReal_mono (min_le_left _ _))) le_rfl
  have ha : G ⁻¹' (history s ⁻¹' E) =ᵐ[(P : Measure _)] F ⁻¹' E := by
    filter_upwards [hg] with ω hw
    have H : history s (G ω) = F ω :=
      funext fun u => congrArg Prod.fst (hw.2 _ (le_min hs u.val_nonneg))
    simp only [mem_preimage,H]
  have eq (u : ℝ) (hu : 0 ≤ u) : (R.restrict (history s ⁻¹' E)).map (position u) =
      ((P : Measure _).restrict (F ⁻¹' E)).map (Z u) := by
    rw [← he,Measure.restrict_map hm (history_meas s hE),Measure.restrict_congr_set ha,
      Measure.map_map (pos_meas u) hm]
    exact Measure.map_congr (ae_restrict_of_ae (hg.mono fun _ hw => congrArg Prod.fst (hw.2 u hu)))
  rw [eq _ (add_nonneg hs ht),eq _ hs]
  apply propagate hn hb q.toMoments hs ht (hf hE)
  have H := regular_ae p s
  rw [← he] at H
  filter_upwards [hg,ae_of_ae_map hm.aemeasurable H] with ω hw h
  exact (show position s (G ω) = Z s ω from congrArg Prod.fst (hw.2 s hs)) ▸ h

theorem semigroup (hn : 2 ≤ n) (hb : b ≠ 0) (hz : z ∈ regularSphere n)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    transition b (s+t) z = stepKernel hn b t ∘ₘ transition b s z := by
  obtain ⟨Q,hQ⟩ := source_exists hn hb hz.2 (nonzero hz)
  have H := path_markov hn hb hQ hs ht MeasurableSet.univ
  simpa only [preimage_univ,Measure.restrict_univ,law hn hb hs hz hQ,
    law hn hb (add_nonneg hs ht) hz hQ] using H

end FlagAreas.Doob
