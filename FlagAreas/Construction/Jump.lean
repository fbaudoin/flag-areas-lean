module

public import FlagAreas.Construction.Symmetric
public import FlagAreas.Area.Matrix

/-! Symmetric jumps by right multiplication with unitary exponentials. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator BigOperators

@[expose] public noncomputable section

namespace FlagAreas.Construction

variable {n : ℕ} {D : Directions n}

def jump (hD : ∀ i j, Skew (D i j)) (k : ℕ) (V : Frame n) (d : Choice n) : Frame n :=
  ⟨flow V (D d.1 d.2.1) (if d.2.2 then radius n k else -radius n k),
    flow_unitary V (hD _ _) _⟩

abbrev PairFn (n : ℕ) := Mat n × Mat n → ℂ

def curve (L : ℂ →L[ℝ] ℝ) (F : PairFn n) (A : Mat n)
    (x : Frame n × Frame n) (t : ℝ) : ℝ :=
  L (F (x.1, flow x.2 A t))

theorem curve_deriv (L : ℂ →L[ℝ] ℝ) {F : PairFn n} (h : Differentiable ℝ F)
    (A : Mat n) (x : Frame n × Frame n) (t : ℝ) :
    HasDerivAt (curve L F A x) (curve L (d₂ A F) A x t) t := by
  exact L.hasFDerivAt.comp_hasDerivAt t
    ((h ((x.1 : Mat n), flow x.2 A t)).hasFDerivAt.comp_hasDerivAt t
      (f := fun s => ((x.1 : Mat n), flow x.2 A s))
      ((hasDerivAt_const t (x.1 : Mat n)).prodMk (flow_deriv x.2 A t)))

theorem curves (L : ℂ →L[ℝ] ℝ) {F : PairFn n} (h : ContDiff ℝ 2 F)
    (A : Mat n) : Curves (curve L F A) (curve L (d₂ A F) A)
      (curve L (d₂ A (d₂ A F)) A) := by
  refine ⟨curve_deriv L (h.differentiable (by norm_num)) A,
    curve_deriv L ((d₂_smooth h A).differentiable (by norm_num)) A, ?_⟩
  have hh : Continuous (d₂ A (d₂ A F)) :=
    ((d₂_smooth h A).continuous_fderiv (by norm_num)).clm_apply
      (continuous_const.prodMk (continuous_snd.mul continuous_const))
  have he : Continuous (fun t : ℝ => NormedSpace.exp (t • A)) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const A t).continuousAt
  exact L.continuous.comp (hh.comp
    ((continuous_subtypeVal.comp continuous_fst.fst).prodMk
      ((continuous_subtypeVal.comp continuous_fst.snd).mul (he.comp continuous_snd))))

def pairOp (D : Directions n) (F : PairFn n) (U V : Frame n) :=
  matrixOperator D (fun M => F (U,M)) V

theorem pairOp_eq {F : PairFn n} (h : ContDiff ℝ 2 F)
    (L : ℂ →L[ℝ] ℝ) (D : Directions n) (U V : Frame n) :
    L (pairOp D F U V) =
      (∑ i, ∑ j, curve L (d₂ (D i j) (d₂ (D i j) F)) (D i j) (U,V) 0)/2 := by
  have he (A : Mat n) :
      deriv (deriv (fun s => F (U,flow V A s))) 0 = d₂ A (d₂ A F) (U,V) := by
    have H' : deriv (fun s => F (U, flow V A s)) =
        fun t => d₂ A F (U, flow V A t) :=
      funext (d₂_deriv (h.differentiable (by norm_num)) A _ _)
    rw [H', d₂_deriv ((d₂_smooth h A).differentiable (by norm_num)), flow_zero]
  have hl (z : ℂ) : L (z/2) = L z/2 := by
    rw [show z/2 = (1/2:ℝ) • z by simp [Complex.real_smul]; ring, map_smul, smul_eq_mul]
    ring
  simp only [pairOp, matrixOperator, he, hl, map_sum, curve, flow_zero]

variable [NeZero n]

theorem pair_accuracy (hD : ∀ i j, Skew (D i j)) {F : PairFn n} (h : ContDiff ℝ 2 F)
    (L : ℂ →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ U V : Frame n,
      |(𝔼 d, L (F (U, jump hD k V d))) - L (F (U,V)) -
        mesh k * L (pairOp D F U V)| ≤ ε * mesh k := by
  have hc : CompactSpace (Frame n × Frame n) := inferInstance
  have H := @symmetric_error n _ (Frame n × Frame n) _ hc _ _ _ (z := fun x : Frame n × Frame n =>
    L (F (x.1,x.2))) (fun i j => curves L h (D i j))
      (by intros; simp [curve]) ε hε
  filter_upwards [H] with k hk U V
  rw [pairOp_eq h]
  exact hk (U,V)

theorem jump_consistent (hD : ∀ i j, Skew (D i j))
    {F : Mat n → ℂ} (h : ContDiff ℝ 2 F) (L : ℂ →L[ℝ] ℝ) :
    Consistent (jump hD) (fun V => L (F V)) (fun V => L (matrixOperator D F V)) := by
  intro ε hε
  filter_upwards [pair_accuracy hD (F := fun z => F z.2)
    (h.comp contDiff_snd) L hε] with k hk V
  exact hk V V

end FlagAreas.Construction
