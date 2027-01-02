module

public import FlagAreas.Transport.Estimate

/-! Characterizing horizontal Brownian motion by projection and the connection. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Transport

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

open FlagAreas.Normal
variable {B : Driver.Noise n Ω}

open Construction.Dyadic

theorem angle_of_connection (p : ContinuousFrame P ℱ U) (ht : 0 ≤ T) (M : Mesh T)
    (j : Fin n) {E : Ω → ℝ}
    (hv : TendstoInMeasure P (meshSum (view (energy j)) U M) atTop E)
    (h : TendstoInMeasure P (meshSum (Bundle.step 0 j) U M) atTop (fun _ => 0)) :
    TendstoInMeasure P (meshSum (view (localAngle j)) U M) atTop (fun _ => 0) := by
  intro ε hε
  apply tendsto_of_subseq_tendsto
  intro b hb
  obtain ⟨a,ha,he⟩ := (hv.comp hb).exists_seq_tendsto_ae
  obtain ⟨c,hc,hc'⟩ := (h.comp (hb.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨a ∘ c,?_⟩
  apply tendstoInMeasure_of_tendsto_ae (fun k =>
    (meshSum_measurable p M ht (angle_smooth j).continuous (b (a (c k)))).aestronglyMeasurable) _ ε hε
  filter_upwards [p.paths,he,hc'] with x hx hx' hy
  have H := defect_limit ht M hx j ((hb.comp ha.tendsto_atTop).comp hc.tendsto_atTop)
    (hx'.comp hc.tendsto_atTop)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using! H.add hy

variable [NeZero n]

theorem of_angle (p : ContinuousFrame P ℱ U) (d : Diffusion P ℱ (projection U))
    (h : ∀ t, 0 ≤ t → ∀ j, TendstoInMeasure P
      (meshSum (view (localAngle j)) U (Mesh.uniform t)) atTop (fun _ => 0)) :
    Unitary.HorizontalProblem P ℱ U := by
  obtain ⟨V,q⟩ := exists_lift d (Strong.start_meas p) (.of_forall fun _ => rfl)
  have E (t : ℝ) (ht : 0 ≤ t) : V t =ᵐ[P] U t := by
    let M := Mesh.uniform t
    obtain ⟨b,hb,he⟩ := (q.converges ht M).exists_seq_tendsto_ae
    obtain ⟨a,ha,ha'⟩ := subsequence_of_angle p ht M (h t ht) hb.tendsto_atTop
    filter_upwards [he,ha'] with x hx hy
    exact tendsto_nhds_unique (hx.comp ha.tendsto_atTop) hy
  have H (k j : ℕ) := E (point k j) (by unfold point; positivity)
  have he : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → V t x = U t x := by
    filter_upwards [q.frame.paths,p.paths,ae_all_iff.mpr fun k => ae_all_iff.mpr (H k)]
      with x hx hy he t ht
    have hs : Tendsto (fun k => sample k t) atTop (𝓝[Ici 0] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨Construction.sample_limit ht,
        .of_forall fun k => (sample_bounds k ht).1.1⟩
    apply tendsto_nhds_unique ((hx t ht).tendsto.comp hs)
    exact ((hy t ht).tendsto.comp hs).congr fun k => (he k (idx k t)).symm
  intro f hf
  apply (q.horizontal f hf).congr
  filter_upwards [he] with x hx t ht
  simp only [hx t ht,and_self]

/-- It suffices to check a single sequence of uniform partitions at each horizon.
The limiting column energies need not be prescribed. -/
theorem criterion (p : ContinuousFrame P ℱ U) :
    Unitary.HorizontalProblem P ℱ U ↔ Diffusion P ℱ (projection U) ∧
      ∀ t, 0 ≤ t → ∀ j, (∃ E : Ω → ℝ, TendstoInMeasure P
        (meshSum (view (energy j)) U (Mesh.uniform t)) atTop E) ∧
        TendstoInMeasure P (meshSum (Bundle.step 0 j) U (Mesh.uniform t)) atTop
          (fun _ => 0) := by
  constructor
  · intro h
    have g := Unitary.horizontal_iff.mp h
    exact ⟨Normal.project p g (.inr rfl),fun t ht j =>
      ⟨⟨_,energy_limit p g ht _ j⟩,Bundle.horizontal_integral p g ht _ 0 j⟩⟩
  rintro ⟨d,h⟩
  apply of_angle p d
  intro t ht j
  obtain ⟨⟨_,hv⟩,he⟩ := h t ht j
  exact angle_of_connection p ht _ j hv he


theorem logarithmic_criterion (p : ContinuousFrame P ℱ U) :
    Unitary.HorizontalProblem P ℱ U ↔ Diffusion P ℱ (projection U) ∧
      ∀ t, 0 ≤ t → ∀ j, TendstoInMeasure P
        (meshSum (view (localAngle j)) U (Mesh.uniform t)) atTop (fun _ => 0) := by
  refine ⟨fun h => ?_,fun h => of_angle p h.1 h.2⟩
  have g := Unitary.horizontal_iff.mp h
  exact ⟨Normal.project p g (.inr rfl),fun t ht => angle_zero p g ht _⟩

omit [NeZero n] in
theorem column_variation (p : ContinuousFrame P ℱ U) (h : Unitary.HorizontalProblem P ℱ U)
    (ht : 0 ≤ T) (M : Mesh T) (j : Fin n) :
    TendstoInMeasure P (meshSum (fun V W : Frame n => ∑ i, ‖W i j - V i j‖^2) U M)
      atTop (fun _ => 2 * (T * (n-1 : ℝ))) := by
  have H := Driver.scalar (energy_limit p (Unitary.horizontal_iff.mp h) ht M j) 2
  refine H.congr (fun N => .of_forall fun x => ?_) .rfl
  simp only [meshSum,increments,view,Finset.mul_sum,energy_eq]

end FlagAreas.Transport
