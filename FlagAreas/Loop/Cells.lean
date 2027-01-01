module

public import FlagAreas.Loop.Rectangle

/-! Small angular neighborhoods of return and their disjoint lifts. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Loop

open FlagAreas.Period ProbabilityTheory

variable {n : ℕ} {x y v : Coord n} {b t ε : ℝ}

open Metric

def slab (k : WindingIndex n) (ε : ℝ) := ball (grid k) ε

def allSlabs (n : ℕ) (ε : ℝ) := ⋃ k : WindingIndex n, slab k ε

theorem slab_meas (ε : ℝ) (k : WindingIndex n) : MeasurableSet (slab k ε) :=
  measurableSet_ball

theorem all_meas (n : ℕ) (ε : ℝ) : MeasurableSet (allSlabs n ε) :=
  MeasurableSet.iUnion (slab_meas ε)

theorem index_eq (hε : ε ≤ 1/2) (k : WindingIndex n) (h : v ∈ slab k ε) :
    index v = k := by
  apply (mem_cell _ _).mp
  intro i
  rw [slab,mem_ball,dist_eq_norm] at h
  have H := (norm_le_pi_norm (v - grid k) i).trans_lt (h.trans_le hε)
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt] at H
  exact ⟨H.1,by unfold corner; linarith [H.2]⟩

theorem slab_integral (k : WindingIndex n) (ε : ℝ) (f : Coord n → ℝ) :
    ∫ w in slab k ε, f w = ∫ v in ball (0 : Coord n) ε, f (v + grid k) := by
  have H := (measurePreserving_add_right volume (grid k)).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (grid k)).measurableEmbedding f (slab k ε)
  have he : (fun x => x + grid k) ⁻¹' slab k ε = ball 0 ε := by
    ext x
    simp [slab,dist_eq_norm]
  rw [he] at H
  exact H.symm

theorem all_integral (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hx : inside x)
    (hy : inside y) (hε : ε ≤ 1/2) :
    ∫ w in allSlabs n ε, turns b t x y w =
      ∫ v in ball (0 : Coord n) ε, Period.kernel b t x y v := by
  have hd : Pairwise (Function.onFun Disjoint (fun k : WindingIndex n => slab k ε)) := by
    intro i j hij
    exact disjoint_left.mpr fun w hi hj =>
      hij ((index_eq hε _ hi).symm.trans (index_eq hε _ hj))
  have H := hasSum_integral_iUnion (slab_meas ε) hd (turns_int hn hb ht hx hy).integrableOn
  simp_rw [slab_integral] at H
  have hc : Continuous (Period.kernel b t x y) :=
    ((wrapped_cont hn hb ht hx hy).comp (wrap_cont n)).re
  refine H.unique (integrate_nonneg ((hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall) ?_ ?_ ?_)
  · intro k
    exact ((turns_cont hn hb ht hx hy).comp (continuous_id.add continuous_const)).aestronglyMeasurable
  · exact .of_forall fun v k => turns_nonneg hn hb ht hx hy _
  · exact .of_forall fun v => pointwise hn hb ht hx hy _

end FlagAreas.Loop
