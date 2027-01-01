module

public import FlagAreas.SkewProduct.Stage
public import FlagAreas.FlagArea

/-! The selected row of a full unitary diffusion has Berger speed √2. -/

open FlagAreas.Berger FlagAreas.Construction
open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.SkewProduct

variable {n : ℕ}


open Uniqueness (Trace)
open ProbabilityTheory

variable {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 m} {𝒢 : Filtration ℝ≥0 k}
    {U : ℝ → Ω → Frame n} {V : ℝ → Γ → Frame 1}
    {S : Finset (Fin n)} {i : Fin n} {B : ℝ≥0 → Noise → ℝ}

variable {r : Fin n}

omit [IsProbabilityMeasure P] in
theorem unitary_diffusion (p : ContinuousFrame P ℱ U) (hp : MatrixProblem direction P ℱ U)
    (r : Fin n) : Diffusion (Real.sqrt 2) P ℱ (rowPath U r) := by
  constructor
  · intro s hs
    have H := p.entry s.toNNReal r
    rw [Real.coe_toNNReal _ hs] at H
    let _ := ℱ s.toNNReal
    exact Measurable.of_eval H
  · have hc : Continuous (fun X : Frame n => X r) :=
      (row_smooth r).continuous.comp continuous_subtypeVal
    exact p.paths.mono fun ω h =>
      ⟨hc.comp_continuousOn h,fun s _ => weights_sum (U s ω) r⟩
  · intro f hf
    let G (M : Mat n) := f (M r)
    have hG : ContDiff ℝ 2 G := hf.comp (row_smooth r)
    have H := hp G hG
    have E : (berger (Real.sqrt 2) : Angular n) = delta := by
      funext a b
      simp [berger,delta,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have he (X : Frame n) : matrixOperator direction G X =
        generator (Real.sqrt 2) f (X r) := row_generator _ X r _
          (by rw [E]; exact unitary_data X r) hf.contDiffAt
    simp_rw [he] at H
    exact H

def rowRead (r : Fin n) (x : Trace n) (t : ℝ≥0) : Row n := x t r

theorem rowRead_meas (r : Fin n) : Measurable (rowRead r) :=
  Measurable.of_eval fun t => (measurable_pi_apply r).comp (measurable_pi_apply t)

def rotatedRow (U : ℝ → Ω → Frame n) (r : Fin n) (B : ℝ≥0 → Noise → ℝ)
    (t : ℝ) (z : Ω × Inputs n) : Row n :=
  fun j => wave (Real.sqrt 2) (B t.toNNReal (z.2 j)) * U t z.1 r j

omit m in
theorem rotated_trace (r : Fin n) :
    tracePath (rotatedRow U r B) = rowRead r ∘ stage Finset.univ U B := by
  funext z t j
  simp [tracePath,rotatedRow,rowRead,stage,mul_comm]

theorem rotated_law [NeZero n] {X : ℝ → Γ → Frame n} {W : Frame n}
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem horizontalDir P ℱ U)
    (q : ContinuousFrame Q 𝒢 X) (hq : MatrixProblem direction Q 𝒢 X)
    (hu : ∀ᵐ x ∂P, U 0 x = W) (hx : ∀ᵐ y ∂Q, X 0 y = W)
    (h : IsBrownianReal B wiener) (hm : ∀ t, Measurable (B t)) (r : Fin n) :
    (P.prod (copies n wiener)).map (polarTrace (rotatedRow U r B)) =
      Q.map (polarTrace (rowPath X r)) := by
  apply polar_law (by rw [rotated_trace]; exact (rowRead_meas _).comp (stage_meas p hm))
    (unitary_diffusion q hq r).toMoments.trace_meas
  rw [rotated_trace,← Measure.map_map (rowRead_meas _) (stage_meas p hm),
    unitary_law p hp q hq hu hx h hm,Measure.map_map (rowRead_meas _) (Uniqueness.trace_meas q)]
  rfl

def areaTrace (r : Fin n) (X : ℝ → Ω → FullFlag n) (A : ℝ → Ω → State n)
    (B : ℝ≥0 → Noise → ℝ) (z : Ω × Inputs n) (t : ℝ≥0) : Coord n × State n :=
  ((X t z.1).weights r, WithLp.toLp 2 fun j => A t z.1 j + Real.sqrt 2 * B t (z.2 j))

theorem input_paths (h : IsBrownianReal B wiener) :
    ∀ᵐ y ∂copies n wiener, ∀ j, Continuous (fun t => B t (y j)) ∧ B 0 (y j) = 0 := by
  rw [ae_all_iff]
  intro j
  have H := measurePreserving_eval (fun _ : Fin n => wiener) j
  exact H.quasiMeasurePreserving.ae (h.cont.and h.eval_zero_ae_eq_zero)

omit m in
theorem trace_eq {x : Ω} {y : Inputs n}
    (hc : ContinuousOn (fun s => U s x) (Ici 0))
    (hn : ∀ s, 0 ≤ s → InChart (U s x) r)
    (hy : ∀ j, Continuous (fun t => B t (y j)) ∧ B 0 (y j) = 0) :
    areaTrace r (projection U) (wind (rowPath U r)) B (x,y) =
      polarTrace (rotatedRow U r B) (x,y) := by
  funext t
  apply Prod.ext
  · funext j
    simp [areaTrace,projection,flag_weights,weights,polarTrace,massPath,masses,rotatedRow]
  · ext j
    have H : ContinuousOn (fun s => rowPath U r s x) (Ici 0) :=
      ((row_smooth r).continuous.comp continuous_subtypeVal).comp_continuousOn hc
    have E := wind_rotate (Z := rowPath U r) (B := B) H hn (hy j).1 (hy j).2 (Real.sqrt 2) t j
    rw [mul_comm (B t (y j))] at E
    exact E.symm

theorem flag_rotation {X : ℝ → Γ → Frame n} {W : Frame n}
    (hn : 2 ≤ n) (hw : InChart W r)
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem horizontalDir P ℱ U)
    (q : ContinuousFrame Q 𝒢 X) (hq : MatrixProblem direction Q 𝒢 X)
    (hu : ∀ᵐ x ∂P, U 0 x = W) (hx : ∀ᵐ y ∂Q, X 0 y = W)
    (h : IsBrownianReal B wiener) (hm : ∀ t, Measurable (B t)) :
    (P.prod (copies n wiener)).map (areaTrace r (projection U) (wind (rowPath U r)) B) =
      Q.map (polarTrace (rowPath X r)) := by
  have : NeZero n := ⟨by omega⟩
  refine Eq.trans (Measure.map_congr ?_) (rotated_law p hp q hq hu hx h hm r)
  have he := hp.nonexit (fun X => horizontal_data X r) hn hw p.paths hu
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae p.paths,
    Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae (input_paths (n := n) h)] with z hz hne hy
  exact trace_eq hz hne hy

end FlagAreas.SkewProduct
