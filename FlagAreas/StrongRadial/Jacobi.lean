module

public import FlagAreas.StrongRadial.Restart
public import FlagAreas.JacobiProcess.Speed

/-! Jacobi evolution of standalone radial solutions. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongRadial

open ProbabilityTheory
open SkewProduct (together)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t : ℝ} [IsProbabilityMeasure P] {c : Rates n}

variable {A : Set Ω}
open TopologicalSpace JacobiProcess Spectral
open SimplexJacobi (raw_cont)
open Endpoint (Index degree)
variable {Z : ℝ → Ω → Coord (n+1)} {Y : Noise (n+1) Ω}



omit [IsProbabilityMeasure P] in
theorem Solution.meas (p : Solution P ℱ X B c) (ht : 0 ≤ t) : Measurable (X t) :=
  (p.seen _ ht).mono (ℱ.le _) le_rfl

theorem Solution.inside [NeZero n] (p : Solution P ℱ X B (off n))
    (hi : ∀ᵐ x ∂P, Dirichlet.inside (X 0 x)) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → Dirichlet.inside (X t x) := by
  obtain ⟨U,Y,_,q,h⟩ := reference 0 p.initial_meas hi p.brownian
  have H (a : ℝ≥0) : ∀ᵐ x ∂P, ∑ i, X a x i = 1 := by
    apply ae_of_ae_map (p.meas a.coe_nonneg).aemeasurable
      (p := fun z => ∑ i, z i = 1)
    rw [q.marginal p (Measure.map_congr h.symm) a.coe_nonneg,
      ae_map_iff (q.meas a.coe_nonneg).aemeasurable
        (measurableSet_eq_fun (by fun_prop) measurable_const)]
    exact .of_forall fun x => weights_sum (U a x) 0
  filter_upwards [p.paths,ae_all_iff.mpr fun k => H (denseSeq ℝ≥0 k)] with x hx he t ht
  have hc : Continuous (fun s : ℝ≥0 => ∑ i, X s x i) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp
      (hx.1.comp_continuous NNReal.continuous_coe fun a => a.coe_nonneg)
  exact ⟨hx.2 t ht,(denseRange_denseSeq ℝ≥0).induction_on (⟨t,ht⟩ : ℝ≥0)
    (p := fun s : ℝ≥0 => ∑ i, X s x i = 1) (isClosed_eq hc (continuous_const (y := (1:ℝ)))) he⟩

theorem Solution.mean (p : Solution P ℱ Z Y (off (n+1)))
    (hi : ∀ᵐ x ∂P, Dirichlet.inside (Z 0 x)) (ht : 0 ≤ t) (i : Index n) :
    ∫ x, SimplexJacobi.raw (shapes 0) i (Z t x) ∂P =
      Real.exp (-SimplexJacobi.loss (shapes (0 : Coord (n+1))) (degree i)*(2*t)) *
        ∫ x, SimplexJacobi.raw (shapes 0) i (Z 0 x) ∂P := by
  obtain ⟨U,D,hp,q,h⟩ := reference 0 p.initial_meas hi p.brownian
  have hA : MeasurableSet[ℱ 0] univ := by let _ := ℱ 0; exact .univ
  have H := (flag_radial hp 0).mode hA (t := t) (by simpa using ht) i
  simp only [Measure.restrict_univ,NNReal.coe_zero,sub_zero,massPoint,
    Geometry.projection,flag_weights] at H
  have hf := (raw_cont (shapes 0) i).aestronglyMeasurable (μ := P.map (Z t))
  rw [← integral_map (p.meas ht).aemeasurable hf,
    q.marginal p (Measure.map_congr h.symm) ht,
    integral_map (q.meas ht).aemeasurable (raw_cont _ i).aestronglyMeasurable]
  refine H.trans (congrArg (_ * ·) (integral_congr_ae ?_))
  exact h.mono fun _ he => congrArg (SimplexJacobi.raw (shapes 0) i) he


theorem Solution.mode (p : Solution P ℱ Z Y (off (n+1)))
    (hi : ∀ᵐ x ∂P, Dirichlet.inside (Z 0 x)) {a : ℝ≥0}
    (ha : MeasurableSet[ℱ a] A) (ht : (a:ℝ) ≤ t) (i : Index n) :
    ∫ x in A, SimplexJacobi.raw (shapes 0) i (Z t x) ∂P =
      Real.exp (-SimplexJacobi.loss (shapes (0 : Coord (n+1))) (degree i)*(2*(t-a))) *
        ∫ x in A, SimplexJacobi.raw (shapes 0) i (Z a x) ∂P := by
  by_cases h : P A = 0
  · simp [Measure.restrict_eq_zero.mpr h]
  have : IsProbabilityMeasure (cond P A) := cond_isProbabilityMeasure h
  have ha' : MeasurableSet[Normal.later ℱ a 0] A := by
    change MeasurableSet[ℱ (a+0)] A
    rwa [add_zero]
  have q := (p.restart a).condition ha'
  have h₀ : ∀ᵐ x ∂cond P A, Dirichlet.inside (tail a Z 0 x) := by
    apply cond_absolutelyContinuous.ae_le
    simp only [tail,add_zero]
    exact (p.inside hi).mono fun _ hx => hx a a.coe_nonneg
  have H := q.mean h₀ (sub_nonneg.mpr ht) i
  simp only [tail,add_sub_cancel,add_zero,ProbabilityTheory.cond,integral_smul_measure,
    smul_eq_mul] at H
  rw [mul_left_comm] at H
  exact mul_left_cancel₀ (ENNReal.toReal_ne_zero.mpr
    ⟨ENNReal.inv_ne_zero.mpr (measure_ne_top _ _),ENNReal.inv_ne_top.mpr h⟩) H

theorem Solution.modes (p : Solution P ℱ Z Y (off (n+1)))
    (hi : ∀ᵐ x ∂P, Dirichlet.inside (Z 0 x)) (z : Point n) :
    ModeLaw P ℱ (fun t x => fixPoint z (Z t x)) (shapes 0) 2 := by
  have K : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → (fixPoint z (Z t x)).val = Z t x := by
    filter_upwards [p.inside hi] with x hx t ht
    simp [fixPoint,(hx t ht).simplex]
  refine ⟨by norm_num,fun ht => (fix_meas z).comp (p.meas ht),?_,?_⟩
  · filter_upwards [p.paths,K] with x hx he
    have H : ContinuousOn (fun s => (fixPoint z (Z s x)).val) (Ici 0) :=
      hx.1.congr fun t ht => he t ht
    rw [continuousOn_iff_continuous_domRestrict] at H ⊢
    exact H.subtype_mk (p := fun v => Endpoint.Simplex v) (fun s => (fixPoint z (Z s x)).property)
  intro a A t ha ht i
  refine Eq.trans (integral_congr_ae ?_) ((p.mode hi ha ht i).trans (congrArg (_ * ·)
    (integral_congr_ae ?_)))
  · filter_upwards [ae_restrict_of_ae K] with x hx
    rw [hx t (a.coe_nonneg.trans ht)]
  · filter_upwards [ae_restrict_of_ae K] with x hx
    rw [hx a a.coe_nonneg]

theorem Solution.stopping (p : Solution P ℱ Z Y (off (n+1)))
    (hi : ∀ᵐ x ∂P, Dirichlet.inside (Z 0 x)) (z : Point n)
    {τ : Ω → ℝ≥0} (hτ : Normal.Known ℱ τ univ) (ha : Normal.Known ℱ τ A) (ht : 0 ≤ t) :
    (P.restrict A).map (fun x => fixPoint z (Z (τ x+t) x)) =
      (((P.restrict A).map (fun x => fixPoint z (Z (τ x) x))).compProd
        (kernel (shapes 0) z (2*t))).snd :=
  (p.modes hi z).strong_transition z hτ ha ht

end FlagAreas.StrongRadial
