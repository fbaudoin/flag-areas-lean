module

public import FlagAreas.Bundle.Extract

/-! Independence of the diagonal driving noise from the whole flag trajectory. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Bundle

variable {n : ℕ} {r : Fin n}
variable {A B D : Mat n} {U : Frame n}

open Complex
open MeasureTheory Driver Area
open scoped NNReal Matrix.Norms.Operator

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Frame n} {Y : Noise n Ω}
    {t : ℝ} {M : Mesh t}

open FlagAreas.Normal FlagAreas.Symmetry FlagAreas.SkewProduct FlagAreas.PathArea
open ProbabilityTheory

variable {Γ : Type*} [b : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 b}
    {Z : ℝ → Γ → Frame n} {V : Frame n} {a : Selection n}
    {W : ℝ≥0 → Berger.Noise → ℝ}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem of_stage (hp : MatrixProblem direction P ℱ X) (h : Solution P ℱ X Y 1 n)
    (hx : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → InChart (X t ω) r)
    (q : ContinuousFrame Q 𝒢 Z)
    (ht : ∀ᵐ ω ∂Q, ∀ t, 0 ≤ t → InChart (Z t ω) r)
    (hs : AllSums Q r (flagCoordinates (projection Z) r) (wind (rowPath Z r)))
    (hw : IsBrownianReal W Berger.wiener) (hm : ∀ t, Measurable (W t))
    (L : (Q.prod (copies n Berger.wiener)).map (stage Finset.univ Z W) =
      P.map (Uniqueness.tracePath X)) :
    P.map (fun x => (flagPath X x,signal Y x)) =
      (P.map (flagPath X)).prod ((copies n Berger.wiener).map (source W)) := by
  have p := h.continuous
  have e := congrArg (Measure.map flags) L
  rw [Measure.map_map (flags_meas n) (stage_meas q hm),
    Measure.map_map (flags_meas n) (Uniqueness.trace_meas p)] at e
  have e₁ : flags ∘ stage Finset.univ Z W = flagPath Z ∘ Prod.fst := funext (flags_stage Z W)
  have e₂ : flags ∘ Uniqueness.tracePath X = flagPath X := funext (flags_trace X)
  rw [e₁,e₂,← Measure.map_map (flagPath_meas q) measurable_fst,
    Measure.map_fst_prod,measure_univ,one_smul] at e
  obtain ⟨a,ha,he⟩ := PathArea.realize q hs ((q.lift ht).paths.mono fun _ hy => hy.2)
  rw [e] at ha
  have HE := extract_trace hp hx h ha
  have H := congrArg (Measure.map (fun z => (flags z,extract a r z))) L
  have Hm := (flags_meas n).prodMk (extract_meas a r)
  rw [Measure.map_map Hm (stage_meas q hm),Measure.map_map Hm (Uniqueness.trace_meas p)] at H
  rw [← e,Measure.map_prod_map _ _ (flagPath_meas q) (source_meas hm)]
  refine Eq.trans (Measure.map_congr ?_) (H.symm.trans (Measure.map_congr ?_))
  · filter_upwards [HE] with x hE
    exact Prod.ext (flags_trace X x).symm hE.symm
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae q.paths,
    Measure.quasiMeasurePreserving_fst.ae ht,Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae (input_paths hw)] with z hc hi' he' hb
  exact Prod.ext (flags_stage Z W z) (extract_stage hc hi' hb he')

end FlagAreas.Bundle
