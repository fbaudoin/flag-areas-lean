module

public import FlagAreas.JacobiProcess.Forward
public import FlagAreas.Berger.Evolution

/-! Polynomial martingale tests characterize the Jacobi transition rule. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}


open FlagAreas.Construction
open scoped NNReal
open SimplexJacobi (raw raw_cont)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Point n} {z : Point n}
open SimplexJacobi (generator raw_poly component normSq)
open Koornwinder (indices)
variable {d : ℕ} {f : Coord (n+1) → ℝ}
open SkewProduct (Regular eval)

def obs (f : Coord (n+1) → ℝ) (w : Point n) : ℂ := f w.val

theorem obs_cont (hf : Poly d f) : Continuous (obs f) :=
  Complex.continuous_ofReal.comp (hf.continuous.comp continuous_subtypeVal)

structure Problem (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (X : ℝ → Ω → Point n)
    (u : Shape (n+1)) (z : Point n) : Prop where
  start : ∀ᵐ ω ∂P, X 0 ω = z
  adapted : ∀ s : ℝ≥0, Measurable[ℱ s] (X s)
  paths : ∀ ω, ContinuousOn (fun t => X t ω) (Ici 0)
  test : ∀ {d : ℕ} {f : Coord (n+1) → ℝ}, Poly d f →
    LocalTest P ℱ (eval X (obs f)) (eval X (obs (generator u f)))

theorem Motion.problem (h : Motion P ℱ X u z) : Problem P ℱ X u z := by
  have p : Regular P ℱ X := ⟨fun _ hf a => hf.measurable.comp (h.adapted a),.of_forall h.paths⟩
  refine ⟨h.start,h.adapted,h.paths,fun {_ _} hf =>
    (SkewProduct.fair p h.paths (obs_cont hf)
      (obs_cont (SimplexJacobi.preserves u hf)) ?_).localTest⟩
  intro a A ha r hr
  simp only [eval,obs,integral_complex_ofReal]
  exact (h.derivative ha hr hf).ofReal_comp

omit [IsProbabilityMeasure P] in
theorem Problem.regular (h : Problem P ℱ X u z) : Regular P ℱ X :=
  ⟨fun _ hf a => hf.measurable.comp (h.adapted a),.of_forall h.paths⟩

omit [IsProbabilityMeasure P] in
theorem bounded (p : Regular P ℱ X) {F G : Point n → ℂ} (hf : Continuous F)
    (hg : Continuous G) : BoundedTest P (eval X F) (eval X G) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨fun _ ht => (SkewProduct.eval_meas p hf ht).aestronglyMeasurable,
    fun _ ht => (SkewProduct.eval_meas p hg ht).aestronglyMeasurable,
    p.paths.mono fun _ hx => hg.comp_continuousOn hx,
    max 0 (max C D),le_max_left _ _, .of_forall fun _ _ _ =>
      ⟨le_max_of_le_right (le_max_of_le_left (hC _ (mem_univ _))),
       le_max_of_le_right (le_max_of_le_right (hD _ (mem_univ _)))⟩⟩

theorem Problem.mode (h : Problem P ℱ X u z) {a : ℝ≥0} {A : Set Ω}
    (ha : MeasurableSet[ℱ a] A) (ht : (a:ℝ) ≤ t) (τ : Index n) :
    ∫ ω in A, raw u τ (X t ω).val ∂P =
      Real.exp (-SimplexJacobi.loss u (degree τ)*(t-a)) * ∫ ω in A, raw u τ (X a ω).val ∂P := by
  let c := SimplexJacobi.loss u (degree τ)
  let M (r : ℝ) := ∫ ω in A, eval X (obs (raw u τ)) r ω ∂P
  let F (r : ℝ) := M r * ↑(Real.exp (c*r))
  have hf := raw_poly u τ
  have hc : ContinuousOn F (Ici (a:ℝ)) :=
    ((SkewProduct.mean_cont h.regular (obs_cont hf) A).mono (Ici_subset_Ici.mpr a.2)).mul
      (by fun_prop)
  have hd (r : ℝ) (hr : (a:ℝ) < r) : HasDerivAt F 0 r := by
    have H := Uniqueness.event_deriv (h.test hf) (bounded h.regular (obs_cont hf)
      (obs_cont (SimplexJacobi.preserves u hf))) (s := (a:ℝ)) a.val_nonneg (A := A) (by rw [Real.toNNReal_coe];exact ha) hr
    convert H.mul (((hasDerivAt_id' r).const_mul c).exp.ofReal_comp) using 1
    simp only [eval,obs,c,SimplexJacobi.raw_eigen u τ (X r _).property,
      integral_complex_ofReal,integral_const_mul]
    push_cast
    ring
  have H := Berger.zero_deriv hc hd ht
  simp only [F,M,eval,obs,integral_complex_ofReal,← Complex.ofReal_mul,Complex.ofReal_inj] at H
  apply mul_right_cancel₀ (Real.exp_ne_zero (c*t))
  rw [H]
  unfold c
  rw [mul_right_comm _ (∫ ω in A, raw u τ (X a ω).val ∂P),← Real.exp_add]
  ring_nf

theorem Problem.motion (h : Problem P ℱ X u z) : Motion P ℱ X u z := by
  refine ⟨h.start,h.adapted,h.paths,?_⟩
  intro a t ht A ha
  apply determine u
  intro τ
  have hc : Continuous (fun w : Point n => raw u τ w.val) := (raw_cont u τ).comp continuous_subtypeVal
  have hm (r : ℝ) (hr : 0 ≤ r) : Measurable (X r) :=
    (h.adapted ⟨r,hr⟩).mono (ℱ.le _) le_rfl
  rw [propagated u z _ (sub_nonneg.mpr ht),
    integral_map (hm t (a.2.trans ht)).aemeasurable hc.aestronglyMeasurable,
    integral_map (hm a a.2).aemeasurable hc.aestronglyMeasurable]
  exact h.mode ha ht τ

theorem problem_iff : Problem P ℱ X u z ↔ Motion P ℱ X u z :=
  ⟨Problem.motion,Motion.problem⟩
end FlagAreas.JacobiProcess
