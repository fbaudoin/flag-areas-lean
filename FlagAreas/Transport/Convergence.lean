module

public import FlagAreas.Transport.Discrete

/-! Recovery of horizontal frames from successive flag observations. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Transport

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem simultaneous {Z : Fin n → ℕ → Ω → ℝ}
    (h : ∀ j, TendstoInMeasure P (Z j) atTop (fun _ => 0))
    (I : Finset (Fin n)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      ∀ᵐ ω ∂P, ∀ j ∈ I, Tendsto (fun k => Z j (a k) ω) atTop (𝓝 0) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,.of_forall fun _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert j I _ ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb,hb'⟩ := ((h j).comp ha.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨a ∘ b,ha.comp hb,?_⟩
    filter_upwards [he,hb'] with ω he hb' l hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact hb'
    exact (he l hl).comp hb.tendsto_atTop

variable [NeZero n]

omit [IsProbabilityMeasure P] in
theorem subsequence_of_angle (p : ContinuousFrame P ℱ U)
    (ht : 0 ≤ T) (M : Mesh T)
    (h : ∀ j, TendstoInMeasure P (meshSum (view (localAngle j)) U M) atTop (fun _ => 0))
    {b : ℕ → ℕ} (hb : Tendsto b atTop atTop) :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      ∀ᵐ ω ∂P, Tendsto (fun k => predict (U 0 ω) (Affine.flags (projection U) ω)
        M (b (a k))) atTop (𝓝 (U T ω)) := by
  obtain ⟨a,ha,he⟩ := simultaneous (fun j => (h j).comp hb)
    Finset.univ
  refine ⟨a,ha,?_⟩
  filter_upwards [he,p.paths] with ω hw hp
  have H : Tendsto (fun k j =>
      Circle.exp (-(meshSum (view (localAngle j)) U M (b (a k)) ω)))
      atTop (𝓝 (1 : Torus n)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [Function.comp_def,neg_zero,Circle.exp_zero,Pi.one_apply] using
      (Circle.exp.continuous.continuousAt.tendsto.comp (hw j (Finset.mem_univ _)).neg)
  have he' : phaseMatrix (1 : Torus n) = 1 := by
    apply Subtype.ext
    change Matrix.diagonal (fun _ => (1 : ℂ)) = _
    exact Matrix.diagonal_one
  have K := (Symmetry.phase_continuous.tendsto _).comp H
  rw [he'] at K
  have L := tendsto_const_nhds (x := U T ω) |>.mul K
  rw [mul_one] at L
  apply L.congr'
  exact ((hb.comp ha.tendsto_atTop).eventually (predict_eq ht M ω hp)).mono fun _ e => e.symm

theorem subsequence (p : ContinuousFrame P ℱ U) (h : MatrixProblem horizontalDir P ℱ U)
    (ht : 0 ≤ T) (M : Mesh T) {b : ℕ → ℕ} (hb : Tendsto b atTop atTop) :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      ∀ᵐ ω ∂P, Tendsto (fun k => predict (U 0 ω) (Affine.flags (projection U) ω)
        M (b (a k))) atTop (𝓝 (U T ω)) := by
  exact subsequence_of_angle p ht M (angle_zero p h ht M) hb

theorem limit (p : ContinuousFrame P ℱ U) (h : MatrixProblem horizontalDir P ℱ U)
    (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (fun N ω => predict (U 0 ω) (Affine.flags (projection U) ω) M N)
      atTop (U T) := by
  have q := Normal.project p h (.inr rfl)
  have hm : Measurable (U 0) :=
    ((frame_observed p 0 le_rfl).mono (ℱ.le _)).measurable
  intro ε hε
  apply tendsto_of_subseq_tendsto
  intro b hb
  obtain ⟨a,_,he⟩ := subsequence p h ht M hb
  refine ⟨a,?_⟩
  exact tendstoInMeasure_of_tendsto_ae
    (fun k => ((predict_meas M (b (a k))).comp (hm.prodMk q.meas)).aestronglyMeasurable) he ε hε


open Construction Construction.Dyadic

theorem pathwise {𝒢 : Filtration ℝ≥0 m} {V : ℝ → Ω → Frame n}
    (p : ContinuousFrame P ℱ U) (h : MatrixProblem horizontalDir P ℱ U)
    (q : ContinuousFrame P 𝒢 V) (g : MatrixProblem horizontalDir P 𝒢 V)
    (init : U 0 =ᵐ[P] V 0)
    (e : ∀ t, 0 ≤ t → projection U t =ᵐ[P] projection V t) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → U t ω = V t ω := by
  have E (t : ℝ) (ht : 0 ≤ t) : U t =ᵐ[P] V t := by
    let M := Mesh.uniform t
    apply tendstoInMeasure_ae_unique (limit p h ht M)
    refine TendstoInMeasure.congr (fun N => ?_) .rfl (limit q g ht M)
    filter_upwards [init,e t ht,ae_all_iff.mpr (fun k => e _ (M.nonneg ht N k))] with ω hw he hk
    have H (k : ℕ) : read (Affine.flags (projection U) ω) M N k =
        read (Affine.flags (projection V) ω) M N k := by
      simp only [read,Affine.flags,Real.coe_toNNReal _ (M.nonneg ht N k),hk]
    have K : Affine.flags (projection U) ω t.toNNReal =
        Affine.flags (projection V) ω t.toNNReal := by
      simp only [Affine.flags,Real.coe_toNNReal _ ht,he]
    rw [predict,predict,funext H,K,hw]
  have H (k j : ℕ) := E (point k j) (by unfold point; positivity)
  filter_upwards [p.paths,q.paths,ae_all_iff.mpr fun k => ae_all_iff.mpr (H k)] with ω hx hy he t ht
  have hs : Tendsto (fun k => sample k t) atTop (𝓝[Ici 0] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨sample_limit ht,.of_forall fun k => (sample_bounds k ht).1.1⟩
  apply tendsto_nhds_unique ((hx t ht).tendsto.comp hs)
  exact ((hy t ht).tendsto.comp hs).congr fun k => (he k (idx k t)).symm

end FlagAreas.Transport
