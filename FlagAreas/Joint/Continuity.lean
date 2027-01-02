module

public import FlagAreas.Geometry.Branches

/-! Continuity of the radial and angular generator on the positive orthant. -/

open Filter Topology Function Set

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ} {f : Test n} {p : Coord n × Coord n}

theorem first_smooth {k : ℕ} (h : ContDiffAt ℝ (k+1) (uncurry f) p) (j : Fin n) :
    ContDiffAt ℝ k (uncurry (dx f j)) p ∧ ContDiffAt ℝ k (uncurry (da f j)) p := by
  have H := h.fderiv_right (m := k) (by simp)
  constructor
  · refine (H.clm_apply (contDiffAt_const (c := (Pi.single j 1,(0 : Coord n))))).congr_of_eventuallyEq ?_
    filter_upwards [h.eventually (by simp)] with z hz
    exact dx_eq (x := z.1) (a := z.2) (hz.differentiableAt (by simp)) j
  · refine (H.clm_apply (contDiffAt_const (c := ((0 : Coord n),Pi.single j 1)))).congr_of_eventuallyEq ?_
    filter_upwards [h.eventually (by simp)] with z hz
    exact da_eq (x := z.1) (a := z.2) (hz.differentiableAt (by simp)) j

theorem joint_continuous (h : ContDiffAt ℝ 2 (uncurry f) p) (hp : ∀ j, 0 < p.1 j) :
    ContinuousAt (uncurry (jointGenerator f)) p := by
  have h₁ (j : Fin n) := first_smooth (k := 1) h j
  have x (j : Fin n) : ContinuousAt (fun z : Coord n × Coord n => z.1 j) p :=
    ((continuous_apply _).comp continuous_fst).continuousAt
  have xx (j i : Fin n) := (first_smooth (k := 0) (h₁ j).1 i).1.continuousAt
  have aa (j i : Fin n) := (first_smooth (k := 0) (h₁ j).2 i).2.continuousAt
  unfold Function.uncurry jointGenerator
  apply ContinuousAt.add
  · refine tendsto_finsetSum _ fun j _ => ?_
    exact ((((continuousAt_const.mul (x j)).mul (continuousAt_const.sub (x j))).ofReal.mul
      (xx j j)).add ((continuousAt_const.mul (continuousAt_const.sub
        (continuousAt_const.mul (x j)))).ofReal.mul (h₁ j).1.continuousAt)).add
      (((continuousAt_const.sub (x j)).div (continuousAt_const.mul (x j))
        (mul_ne_zero (by norm_num) (hp j).ne')).ofReal.mul (aa j j))
  refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ => ?_
  exact ((((continuousAt_const.mul (x j)).mul (x i)).ofReal.mul (xx j i))).add
    (continuousAt_const.mul (aa j i))

end FlagAreas.Geometry
