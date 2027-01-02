module

public import FlagAreas.StrongRadial.Jacobi

/-! The law of the radial path and the angular Brownian coordinates. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongAngle

open ProbabilityTheory
open SkewProduct (together)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t : ℝ} [IsProbabilityMeasure P] {c : Rates n}

open StrongRadial (History lower)
variable {Γ : Type*} [m' : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 m'} {Y : Noise n Γ} {Z : ℝ → Γ → Coord n}
    {A : ℝ → Ω → State n} {D : ℝ → Γ → State n}


abbrev Data (n : ℕ) := (ℝ≥0 → Coord n) × History n

def pack (X : ℝ → Ω → Coord n) (B : Noise n Ω) (x : Ω) : Data n :=
  (fun t => X t x, lower B x)

def mask (v : History n) : History n :=
  fun t i => if i.1 < i.2 then 0 else v t i

theorem mask_meas : Measurable (mask (n := n)) := by
  refine Measurable.of_eval fun t => Measurable.of_eval fun i => ?_
  by_cases h : i.1 < i.2
  · simp only [mask,h,↓reduceIte];exact measurable_const
  · simp only [mask,h,↓reduceIte]
    exact (measurable_pi_apply i).comp (measurable_pi_apply t)

omit [IsProbabilityMeasure P] in
theorem pack_meas (p : StrongRadial.Solution P ℱ X B c) : Measurable (pack X B) :=
  (Measurable.of_eval (f := fun x (a : ℝ≥0) => X a x) fun a => p.meas a.coe_nonneg).prodMk
    (mask_meas.comp (Measurable.of_eval (f := Strong.record B)
      fun s => Strong.read p.brownian s.coe_nonneg))

theorem pack_law (p : StrongRadial.Solution P ℱ X B c) (q : StrongRadial.Solution Q 𝒢 Z Y c)
    (init : Q.map (Z 0) = P.map (X 0)) :
    Q.map (pack Z Y) = P.map (pack X B) := by
  have H := (indepFun_iff_map_prod_eq_prod_map_map (pack_meas p).fst.aemeasurable
    (pack_meas p).snd.aemeasurable).mp p.independent
  have K := (indepFun_iff_map_prod_eq_prod_map_map (pack_meas q).fst.aemeasurable
    (pack_meas q).snd.aemeasurable).mp q.independent
  refine K.trans (Eq.trans ?_ H.symm)
  refine congrArg₂ Measure.prod (p.law q init) ?_
  have h := Strong.past_law q.brownian p.brownian
    (A := univ) (D := univ) (by let _ := 𝒢 0; exact .univ) (by let _ := ℱ 0; exact .univ)
    (by simp)
  rw [Measure.restrict_univ,Measure.restrict_univ] at h
  have e := congrArg (Measure.map mask) h
  rw [Measure.map_map mask_meas (Measurable.of_eval (f := Strong.record Y)
    fun s => Strong.read q.brownian s.coe_nonneg),
    Measure.map_map mask_meas (Measurable.of_eval (f := Strong.record B)
    fun s => Strong.read p.brownian s.coe_nonneg)] at e
  exact e

end FlagAreas.StrongAngle
