module

public import FlagAreas.Area.Matrix
public import FlagAreas.Area.Overlay

/-! Any smooth two-point increment zero on the diagonal has Cauchy
sums under the global matrix martingale problem. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Area

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}

abbrev PairParam (n : ℕ) := Mat n × Mat n × ℝ × ℝ

def pairParam (p : Frame n × Frame n × Coeff) : PairParam n :=
  (p.1, p.2.1, p.2.2.1.val, p.2.2.2.val)

def mismatch (f : Mat n × Mat n → ℝ) (z : PairParam n × Mat n) :=
  f (z.1.2.1,z.2) - f (z.1.2.1,z.1.1) - f (z.1.1,z.2)

def testMismatch (f : Mat n × Mat n → ℝ) (z : PairParam n × Mat n) : ℂ :=
  Complex.ofReal (2 * z.1.2.2.1 * mismatch f z + z.1.2.2.2 * (mismatch f z)^2)

theorem mismatch_smooth {f : Mat n × Mat n → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (testMismatch f) := by
  have H : ContDiff ℝ 2 (mismatch f) := by
    unfold mismatch
    exact ((hf.comp (contDiff_fst.snd.fst.prodMk contDiff_snd)).sub
      (hf.comp (contDiff_fst.snd.fst.prodMk contDiff_fst.fst))).sub
      (hf.comp (contDiff_fst.fst.prodMk contDiff_snd))
  unfold testMismatch
  exact Complex.ofRealCLM.contDiff.comp
    (((contDiff_const.mul contDiff_fst.snd.snd.fst).mul H).add
      (contDiff_fst.snd.snd.snd.mul (H.pow 2)))

def mismatchDrift (D : Directions n) (f : Mat n × Mat n → ℝ) (p : Frame n × Frame n × Coeff)
    (V : Frame n) := matrixOperator D (fun M => testMismatch f (pairParam p,M)) V

theorem mismatch_zero {f : Mat n × Mat n → ℝ} (hz : ∀ V : Frame n, f (V,V) = 0)
    (V : Frame n) (c : Coeff) : mismatchDrift D f (V,V,c) V = 0 := by
  have H (M : Mat n) : testMismatch f (pairParam (V,V,c), M) = 0 := by
    simp [pairParam, testMismatch, mismatch, hz]
  simp [mismatchDrift, matrixOperator, H]

theorem mismatch_controlled {f : Mat n × Mat n → ℝ} (hf : ContDiff ℝ 2 f)
    (hz : ∀ V : Frame n, f (V,V) = 0)
    (p : ContinuousFrame P ℱ U) (problem : MatrixProblem D P ℱ U) :
    Tagged.Controlled P ℱ U (difference (view f)) (mismatchDrift D f) := by
  have hc : Continuous (Function.uncurry (view f)) :=
    hf.continuous.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))
  refine ⟨frame_observed p, p.paths, ?_, ?_, ?_, ?_⟩
  · exact ((hc.comp (continuous_fst.snd.prodMk continuous_snd)).sub
      (hc.comp (continuous_fst.snd.prodMk continuous_fst.fst))).sub
      (hc.comp (continuous_fst.fst.prodMk continuous_snd))
  · exact parameter_drift (show Continuous (pairParam (n := n)) by unfold pairParam; fun_prop)
      (mismatch_smooth hf) D
  · intro x y
    simp [difference, view, hz]
  · intro a
    exact problem (fun M => testMismatch f (pairParam a,M))
      ((mismatch_smooth hf).comp (contDiff_const.prodMk contDiff_id))

theorem matrix_stable [IsProbabilityMeasure P] {f : Mat n × Mat n → ℝ} (hf : ContDiff ℝ 2 f)
    (hz : ∀ V : Frame n, f (V,V) = 0)
    (p : ContinuousFrame P ℱ U) (problem : MatrixProblem D P ℱ U) {T : ℝ} (ht : 0 ≤ T) :
    Stable P (meshSum (view f) U (Mesh.uniform T)) := by
  have hc : CompactSpace (Frame n) := inferInstance
  exact @stable_of_difference (Frame n) Ω T _ hc _ P _ ℱ U _ _
    (mismatch_controlled hf hz p problem) hz (mismatch_zero hz) ht

theorem matrix_close [IsProbabilityMeasure P] {f : Mat n × Mat n → ℝ} (hf : ContDiff ℝ 2 f)
    (hz : ∀ V : Frame n, f (V,V) = 0)
    (p : ContinuousFrame P ℱ U) (problem : MatrixProblem D P ℱ U) {T : ℝ} (ht : 0 ≤ T)
    (A B : Mesh T) : Close P (meshSum (view f) U A) (meshSum (view f) U B) := by
  have hc : CompactSpace (Frame n) := inferInstance
  exact @close_partitions (Frame n) Ω T _ hc _ P _ ℱ U _ _
    (mismatch_controlled hf hz p problem) hz (mismatch_zero hz) ht A B

end FlagAreas.Area
