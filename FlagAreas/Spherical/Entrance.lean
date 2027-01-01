module

public import FlagAreas.Spherical.Start
public import FlagAreas.Lamperti.Path
public import FlagAreas.Normal.Entrance

/-! Entrance into every regular coordinate at all strictly positive times. -/

open Filter Topology MeasureTheory Set Matrix Complex
open FlagAreas.Geometry hiding normalized
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Spherical

open Berger Construction
open scoped FlagAreas.Normal
variable {n : ℕ} {b : ℝ} {z : Row n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {Z : ℝ → Ω → Row n}

open Lamperti.Brownian (read_set safe_meas)

theorem safe_event (n : ℕ) (s : ℝ≥0) :
    ∃ E : Set (ℝ≥0 → Row n), MeasurableSet E ∧
      ∀ γ, Continuous γ → (γ ∈ E ↔ ∀ t : ℝ≥0, ∀ i, γ (s+t) i ≠ 0) := by
  obtain ⟨U,hU,he⟩ := read_set (safe_meas (n := n))
  let shift (γ : ℝ≥0 → Row n) (t : ℝ≥0) := γ (s+t)
  have hm : Measurable shift := Measurable.of_eval fun _ => measurable_pi_apply _
  refine ⟨_,hm hU,fun γ hc => ?_⟩
  let G : Lamperti.Brownian.Path n := ⟨shift γ,hc.comp (continuous_const.add continuous_id)⟩
  exact Set.ext_iff.mp he G

open Mixture

theorem horizontal (hn : 0 < n) (ν : Measure (Row n)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ z ∂ν, OnSphere z) :
    ∃ (R : ProbabilityMeasure (Space n)) (ℱ : Filtration ℝ≥0
      (inferInstance : MeasurableSpace (Space n))) (Z : ℝ → Space n → Row n),
      Diffusion 0 R ℱ Z ∧ (R : Measure _).map (Z 0) = ν ∧
      ∀ᵐ ω ∂(R : Measure _), ∀ t, 0 < t → ∀ i, Z t ω i ≠ 0 := by
  let : NeZero n := ⟨hn.ne'⟩
  let r : Fin n := ⟨0,hn⟩
  let μ := ν.map (sectionFrame r)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (section_meas r).aemeasurable).mpr inferInstance
  obtain ⟨Q,U,q,hi,hq,hc⟩ := matrix_solution_continuous (1 : Frame n) horizontalDir_skew
  let R := μ.prod (Q : Measure (Sample n))
  have C := motion_cont μ q
  have K := motion_problem μ q hq hc
  have hd : basis 0 (n := n) = horizontalDir := by
    funext i j
    simp [basis,horizontalDir]
  have H : Model 0 R (enlarged n (history (Q : Measure (Sample n)))) (flipPath (motion U)) :=
    ⟨flip_cont C,by rw [hd];exact K⟩
  refine ⟨R.toProbabilityMeasure,_,_,H.diffusion r,?_,?_⟩
  · change R.map (Metric.column r ∘ motion U 0) = ν
    have hm := Normal.observed C le_rfl
    have he : R.map (motion U 0) = μ := motion_initial hi
    rw [← Measure.map_map (Metric.column_cont r).measurable hm,he,
      show μ = ν.map (sectionFrame r) from rfl,Measure.map_map (Metric.column_cont r).measurable
        (section_meas r),Measure.map_congr (show Metric.column r ∘ sectionFrame r =ᵐ[ν] id from
          hν.mono fun _ hz => section_spec r hz),Measure.map_id]
  have e := (Normal.project C K (.inr rfl)).entrance
  filter_upwards [e] with ω hw t ht i
  have hp := hw t ht i r
  change motion U t ω i r ≠ 0
  intro h
  simp [projection,flag_weights,weights,h] at hp


variable [IsProbabilityMeasure P]

theorem entrance (hn : 0 < n) (p : Diffusion b P ℱ Z) :
    ∀ᵐ ω ∂P, ∀ t, 0 < t → ∀ i, Z t ω i ≠ 0 := by
  have hm := p.meas le_rfl
  have := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr (inferInstance : IsProbabilityMeasure P)
  obtain ⟨R,𝒢,W,q,he,hW⟩ := horizontal hn (P.map (Z 0))
    ((ae_map_iff hm.aemeasurable sphere_compact.isClosed.measurableSet).mpr
      (p.paths.mono fun _ hw => hw.2 0 le_rfl))
  obtain ⟨B,hB,hb,hc⟩ := brownian_exists
  have H := horizontal_rotation q p hB hb he
  have hd := q.toMoments.rotated hB.toIsPreBrownianReal hb
    (c := b) (d := b) (by ring)
  have later (s : ℝ≥0) (hs : 0 < s) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ i, Z (s+t : ℝ≥0) ω i ≠ 0 := by
    obtain ⟨E,hE,h⟩ := safe_event n s
    have h₀ : ∀ᵐ γ ∂P.map (tracePath Z), γ ∈ E := by
      rw [← H]
      apply (ae_map_iff hd.trace_meas.aemeasurable hE).mpr
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hW,
        Measure.quasiMeasurePreserving_fst.ae q.paths] with ω hw hp
      have hwc : Continuous (tracePath W ω.1) :=
        hp.1.comp_continuous NNReal.continuous_coe fun t => t.val_nonneg
      have hr : Continuous (tracePath (rotate W B b) ω) := by
        have he' : tracePath (rotate W B b) ω =
            fun t => wave b (B t ω.2) • tracePath W ω.1 t := by
          funext t
          simp [tracePath,rotate]
        rw [he']
        exact ((show Continuous (wave b) by unfold wave;fun_prop).comp (hc ω.2)).smul hwc
      apply (h _ hr).mpr
      intro t i
      exact mul_ne_zero (Complex.exp_ne_zero _) (hw _ (show (0:ℝ) < ↑(s+t) by positivity) i)
    filter_upwards [ae_of_ae_map p.toMoments.trace_meas.aemeasurable h₀,p.paths] with ω hω hp
    exact (h _ (hp.1.comp_continuous NNReal.continuous_coe fun t => t.val_nonneg)).mp hω
  let a (k : ℕ) : ℝ≥0 := ⟨1/((k:ℝ)+1),by positivity⟩
  filter_upwards [ae_all_iff.mpr fun k => later (a k)
    (show (0:ℝ) < 1 / ((k:ℝ)+1) by positivity)] with ω hw t ht
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt ht
  have h := hw k ⟨t-a k,sub_nonneg.mpr hk.le⟩
  change ∀ i, Z ((a k : ℝ) + (t - a k)) ω i ≠ 0 at h
  rwa [add_sub_cancel] at h

end FlagAreas.Spherical
