module

public import FlagAreas.Construction.Distance
public import FlagAreas.Construction.Jump

/-! A smooth squared distance dominating the matrix operator distance. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator BigOperators

@[expose] public noncomputable section

namespace FlagAreas.Construction

variable {n : ℕ} {D : Directions n}

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (Module.finrank ℝ (Mat n)))

def coords (n : ℕ) : Mat n ≃L[ℝ] Ambient n :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

def stretch (e : E ≃L[ℝ] G) : E →L[ℝ] G :=
  ‖e.symm.toContinuousLinearMap‖ • e.toContinuousLinearMap

theorem stretch_dist (e : E ≃L[ℝ] G) (x y : E) :
    dist x y ≤ dist (stretch e x) (stretch e y) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  simpa [stretch, norm_smul] using e.symm.toContinuousLinearMap.le_opNorm (e (x-y))

end

def embed (n : ℕ) : Mat n →L[ℝ] Ambient n := stretch (coords n)

theorem embed_bound (U V : Frame n) :
    dist U V ≤ dist (embed n U) (embed n V) :=
  stretch_dist (coords n) U V

def squareCost (n : ℕ) : PairFn n :=
  fun p => Complex.ofReal (‖embed n p.1 - embed n p.2‖^2)

theorem squareCost_smooth (n : ℕ) : ContDiff ℝ 2 (squareCost n) := by
  exact Complex.ofRealCLM.contDiff.comp
    ((((embed n).contDiff.comp contDiff_fst).sub
      ((embed n).contDiff.comp contDiff_snd)).norm_sq ℝ)

theorem pairOp_cont {F : PairFn n} (h : ContDiff ℝ 2 F) (D : Directions n) :
    Continuous (Function.uncurry (pairOp D F)) :=
  parameter_drift (param := fun U : Frame n => (U : Mat n)) continuous_subtypeVal h D

theorem frame_control [NeZero n] (hD : ∀ i j, Skew (D i j)) :
    ∃ C : ℝ, Control (jump hD) (cost fun V : Frame n => embed n V) C := by
  have hc := Complex.continuous_re.comp (pairOp_cont (squareCost_smooth n) D)
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨10 * (1 + |M|), distance_control
    ((embed n).continuous.comp continuous_subtypeVal) embed_bound (by positivity) ?_⟩
  filter_upwards [pair_accuracy hD (squareCost_smooth n) Complex.reCLM zero_lt_one]
    with k hk U V
  have he := (abs_le.mp (hk U V)).2
  have hm : (pairOp D (squareCost n) U V).re ≤ |M| :=
    (le_abs_self _).trans ((hM (U,V) (mem_univ _)).trans (le_abs_self _))
  simp only [cost, dist_eq_norm, Function.comp_apply]
  simp only [Complex.reCLM_apply, squareCost, Complex.ofReal_re] at he
  linarith [mul_le_mul_of_nonneg_left hm (mesh_pos k).le]

end FlagAreas.Construction
