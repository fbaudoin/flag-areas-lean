module

public import FlagAreas.SkewProduct.Independent

/-! Horizontal row laws depend only on the initial row. The initial flag may be random. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Berger
open scoped NNReal Matrix.Norms.Operator FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.SkewProduct

open Mixture Construction Area

variable {n : ℕ} {r : Fin n} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 m} {𝒢 : Filtration ℝ≥0 k}
    {U : ℝ → Ω → Frame n} {T : ℝ → Γ → Frame n} {V : Frame n}

omit [IsProbabilityMeasure P] in
theorem row_meas (p : ContinuousFrame P ℱ U) (r : Fin n) :
    Measurable (tracePath (rowPath U r)) :=
  (rowRead_meas r).comp (Uniqueness.trace_meas p)

/-- Compare with a translate of a process started from the identity.
At fixed initial row, left multiplication forgets the other rows. -/
theorem row_law [NeZero n] (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem horizontalDir P ℱ U) (hi : ∀ᵐ x ∂P, U 0 x r = V r)
    (q : ContinuousFrame Q 𝒢 T) (hq : MatrixProblem horizontalDir Q 𝒢 T)
    (h0 : ∀ᵐ x ∂Q, T 0 x = 1) (hc : ∀ x, ContinuousOn (fun t => T t x) (Ici 0)) :
    P.map (tracePath (rowPath U r)) = Q.map (tracePath (rowPath (shifted V T) r)) := by
  let μ := P.map (U 0)
  have hm := Normal.observed p le_rfl
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have g := motion_cont μ q
  have H := congrArg (Measure.map Symmetry.entries) (motion_initial (μ := μ) h0)
  rw [Measure.map_map (Normal.entry_embedding n).measurable (Normal.observed g le_rfl)] at H
  have e := Uniqueness.law horizontalDir_skew p hp g (motion_problem μ q hq hc)
    ((Measure.map_map (Normal.entry_embedding n).measurable hm).symm.trans H.symm)
  have E := congrArg (Measure.map (rowRead r)) e
  rw [Measure.map_map (rowRead_meas r) (Uniqueness.trace_meas p),
    Measure.map_map (rowRead_meas r) (Uniqueness.trace_meas g)] at E
  have hv : ∀ᵐ W ∂μ, W r = V r :=
    (ae_map_iff hm.aemeasurable (measurableSet_eq_fun
      ((measurable_pi_apply r).comp (Normal.entry_embedding n).measurable) measurable_const)).mpr hi
  refine E.trans (Eq.trans (Measure.map_congr (g := tracePath (rowPath (shifted V T) r) ∘ Prod.snd) ?_) ?_ :
    _ = Q.map (tracePath (rowPath (shifted V T) r)))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv] with z hz
    funext t j
    change ((z.1 : Mat n) * (T t z.2 : Mat n)) r j = ((V : Mat n) * (T t z.2 : Mat n)) r j
    simp only [Matrix.mul_apply,hz]
  · rw [← Measure.map_map (row_meas (shifted_cont V q) r) measurable_snd,
      Measure.map_snd_prod,measure_univ,one_smul]

theorem positive_row {V W : Frame n} (hv : Immersion.Positive r V)
    (hw : Immersion.Positive r W) (he : weights V r = weights W r) : V r = W r := by
  funext j
  have E : ‖V r j‖ ^ 2 = ‖W r j‖ ^ 2 := congrFun he j
  have e : ‖V r j‖ = ‖W r j‖ := by nlinarith [norm_nonneg (V r j),norm_nonneg (W r j)]
  calc
    _ = _ := (Complex.norm_mul_exp_arg_mul_I (V r j)).symm
    _ = W r j := by rw [e,hv.2 j,← hw.2 j,Complex.norm_mul_exp_arg_mul_I]

variable {X : ℝ → Ω → FullFlag n} {A : ℝ → Ω → State n} {x : Coord n}

def pairPath (r : Fin n) (X : ℝ → Ω → FullFlag n) (A : ℝ → Ω → State n) (ω : Ω)
    (t : ℝ≥0) : Coord n × State n := ((X t ω).weights r,A t ω)

/-- A reference law for the full mass and area path, on a deterministic frame
with the same masses. No independence at time zero is assumed. -/
theorem reference_row (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r)
    (hx : ∀ᵐ ω ∂P, (X 0 ω).weights r = x)
    (hs : IsArea P r (flagCoordinates X r) A)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t => A t ω) (Ici 0)) :
    ∃ (R : ProbabilityMeasure (Sample n)) (𝒜 : Hist n) (T : ℝ → Sample n → Frame n) (V : Frame n),
      InChart V r ∧ weights V r = x ∧
      ContinuousFrame R 𝒜 T ∧
      MatrixProblem horizontalDir R 𝒜 T ∧
      (∀ᵐ ω ∂(R : Measure _), T 0 ω = V) ∧
      P.map (pairPath r X A) = (R : Measure _).map (polarTrace (rowPath T r)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a,h⟩ := Immersion.reconstruct hn p hi
  let L := Immersion.recovered a r X
  have he : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → (X t ω).weights r = weights (L t ω) r := by
    filter_upwards [h.projection] with ω ho t ht
    rw [← (ho t ht).2.1,projection,flag_weights]
  have hw : ∀ᵐ ω ∂P, weights (L 0 ω) r = x :=
    (he.and hx).mono fun _ e => (e.1 0 le_rfl).symm.trans e.2
  obtain ⟨ω,hω,hv⟩ := (h.initial.and hw).exists
  let W := L 0 ω
  have hf : ∀ᵐ y ∂P, L 0 y r = W r :=
    (h.initial.and hw).mono fun _ e => positive_row e.1 hω (e.2.trans hv.symm)
  obtain ⟨R,Y,q,h0,hq,hy⟩ := matrix_solution_continuous (1 : Frame n) horizontalDir_skew
  have g := shifted_cont W q
  refine ⟨R,_,shifted W Y,W,hω.1,hv,g,shifted_problem W hq,
    h0.mono (fun _ e => by simp [shifted,e]),?_⟩
  refine (Measure.map_congr ?_).trans (polar_law (row_meas h.cont r) (row_meas g r)
    (row_law h.cont h.problem hf q hq h0 hy))
  filter_upwards [he,h.identify p (p.random_affine hi) hs hc] with y ey ea
  funext t
  exact Prod.ext (ey t t.2) (ea t t.2)

end FlagAreas.SkewProduct
