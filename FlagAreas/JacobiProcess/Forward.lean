module

public import FlagAreas.JacobiProcess.Motion
public import FlagAreas.SkewProduct.Fair

/-! Propagation of polynomial expectations on past events. -/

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

theorem propagated (u : Shape (n+1)) (z : Point n) (μ : Measure (Point n)) [IsFiniteMeasure μ]
    (ht : 0 ≤ t) (τ : Index n) :
    ∫ w, raw u τ w.val ∂(μ.compProd (kernel u z t)).snd =
      Real.exp (-SimplexJacobi.loss u (degree τ)*t) * ∫ w, raw u τ w.val ∂μ := by
  have hc : Continuous (fun w : Point n => raw u τ w.val) := (raw_cont u τ).comp continuous_subtypeVal
  rw [Measure.snd,integral_map measurable_snd.aemeasurable hc.aestronglyMeasurable,
    Measure.integral_compProd]
  · simp only [(mode u z τ).action _ ht,integral_const_mul]
  exact (hc.comp continuous_snd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem expand (u : Shape (n+1)) (μ : Measure (Point n)) [IsFiniteMeasure μ]
    (hf : Poly d f) :
    ∫ w, f w.val ∂μ = ∑ τ ∈ indices n d,
      component u τ f / normSq u τ * ∫ w, raw u τ w.val ∂μ := by
  let c (τ : Index n) := component u τ f / normSq u τ
  have e (w : Point n) : f w.val = ∑ τ ∈ indices n d, c τ * raw u τ w.val := by
    refine (SimplexJacobi.poly_expansion u hf w.property).symm.trans ?_
    exact Finset.sum_congr rfl fun τ _ => by unfold c;ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun τ _ => (point_int (μ := μ)
    (f := fun w => raw u τ w.val) (by fun_prop)).const_mul _)]
  simp_rw [integral_const_mul]
  rfl

variable {a : ℝ≥0} {A : Set Ω}

theorem Motion.expansion (h : Motion P ℱ X u z) (ha : MeasurableSet[ℱ a] A) (ht : (a:ℝ) ≤ t)
    (hf : Poly d f) :
    ∫ ω in A, f (X t ω).val ∂P = ∑ τ ∈ indices n d,
      component u τ f / normSq u τ * (Real.exp (-SimplexJacobi.loss u (degree τ)*(t-a)) *
        ∫ w, raw u τ w.val ∂(P.restrict A).map (X a)) := by
  rw [← integral_map (h.meas (a.2.trans ht)).aemeasurable
    (show Continuous (fun w : Point n => f w.val) from hf.continuous.comp continuous_subtypeVal).aestronglyMeasurable,
    h.markov a t ht A ha,expand u _ hf]
  simp_rw [propagated u z _ (sub_nonneg.mpr ht)]

theorem Motion.derivative (h : Motion P ℱ X u z) (ha : MeasurableSet[ℱ a] A) (ht : (a:ℝ) < t)
    (hf : Poly d f) :
    HasDerivAt (fun r => ∫ ω in A, f (X r ω).val ∂P)
      (∫ ω in A, generator u f (X t ω).val ∂P) t := by
  rw [h.expansion ha ht.le (SimplexJacobi.preserves u hf)]
  let M (τ : Index n) := ∫ w, raw u τ w.val ∂(P.restrict A).map (X a)
  let F (τ : Index n) (r : ℝ) :=
    component u τ f / normSq u τ * (Real.exp (-SimplexJacobi.loss u (degree τ)*(r-a)) * M τ)
  refine HasDerivAt.congr_of_eventuallyEq (f := fun r => ∑ τ ∈ indices n d, F τ r) ?_
    ((lt_mem_nhds ht).mono fun r hr => h.expansion ha (le_of_lt hr) hf)
  apply HasDerivAt.fun_sum
  intro τ _
  rw [SimplexJacobi.component_generator u τ hf]
  convert (((((hasDerivAt_id' t).sub_const (a:ℝ)).const_mul
    (-SimplexJacobi.loss u (degree τ))).exp).mul_const (M τ)).const_mul
      (component u τ f / normSq u τ) using 1
  unfold M
  ring

end FlagAreas.JacobiProcess
