module

public import FlagAreas.JacobiProcess.Fourth
public import FlagAreas.JacobiProcess.Pair

/-! Fourth moments on raw paths and the continuous modification. -/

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
variable {z : Point n} {P : Measure (Raw ℝ (Point n))} [IsProbabilityMeasure P]

theorem point_bound (u : Shape (n+1)) (z w : Point n) (ht : 0 ≤ t) (i : Fin (n+1)) :
    ∫ v, delta i (w.val i) 4 v.val ∂kernel u z t w ≤ cap u ^ 2 * t ^ 2 := by
  have hc : Continuous (fun v : Point n => delta i (w.val i) 4 v.val) :=
    (delta_poly i _ 4).continuous.comp continuous_subtypeVal
  change (∫ v, delta i (w.val i) 4 v.val ∂(transition u t w.val).map (fixPoint z)) ≤ _
  rw [integral_map (fix_meas z).aemeasurable hc.aestronglyMeasurable]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (fourth u w.property ht i)
  filter_upwards [fix_ae u z w t] with y hy
  rw [hy]

theorem distance (v w : Point n) :
    dist v w ^ 4 ≤ ∑ i, delta i (v.val i) 4 w.val := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => dist (v.val j) (w.val j)) Finset.univ_nonempty
  have H : dist v w ≤ dist (v.val i) (w.val i) :=
    (dist_pi_le_iff dist_nonneg).mpr (fun j => hi j (Finset.mem_univ _))
  apply (pow_le_pow_left₀ dist_nonneg H 4).trans
  apply le_trans _ (Finset.single_le_sum (f := fun j => delta j (v.val j) 4 w.val)
    (fun _ _ => by unfold delta;positivity) (Finset.mem_univ i))
  rw [dist_comm,Real.dist_eq,Even.pow_abs (by decide : Even 4)]
  exact le_rfl

theorem path_fourth (h : Skeleton.Law (kernel u z) z P) :
    Fourth P (Raw.eval (I := ℝ)) ((n+1:ℝ) * cap u ^ 2) := by
  have hi (s t : ℝ) : Integrable (fun p => dist (Raw.eval s p) (Raw.eval t p)^4) P :=
    (show Continuous _ from ((Raw.continuous_eval s).dist (Raw.continuous_eval t)).pow 4).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨by positivity,fun t _ => (Raw.continuous_eval t).measurable,
    fun s t _ _ => hi s t,fun s t hs ht => ?_⟩
  let F (p : Point n × Point n) := dist p.1 p.2 ^ 4
  have hc : Continuous F := by unfold F; fun_prop
  have he := integral_map (show Measurable (fun p : Raw ℝ (Point n) =>
    (Raw.eval s p,Raw.eval t p)) by fun_prop).aemeasurable (μ := P) hc.aestronglyMeasurable
  rw [joint h hs ht,Measure.integral_compProd (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))] at he
  refine he.ge.trans ?_
  have hi' := (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := (P.map (Raw.eval s)).compProd (kernel u z (t-s)))).integral_compProd
  have := (Measure.isProbabilityMeasure_map_iff (Raw.continuous_eval s).measurable.aemeasurable
    (μ := P)).mpr inferInstance
  apply le_trans _ (show (∫ _w, (n+1:ℝ) * cap u ^ 2 * (t-s)^2 ∂P.map (Raw.eval s)) ≤ _ by simp)
  apply integral_mono hi' (integrable_const _)
  intro w
  have hi'' (i : Fin (n+1)) := point_int (μ := kernel u z (t-s) w)
    (f := fun v => delta i (w.val i) 4 v.val) ((delta_poly i _ _).continuous.comp continuous_subtypeVal)
  refine (integral_mono (point_int (by fun_prop)) (integrable_finsetSum _ (fun i _ => hi'' i))
    (fun v => distance w v)).trans ?_
  rw [integral_finsetSum _ (fun i _ => hi'' i)]
  apply (Finset.sum_le_sum (fun i _ => point_bound u z w (sub_nonneg.mpr ht) i)).trans
  simp [mul_assoc]


theorem version (h : Skeleton.Law (kernel u z) z P) :
    ∃ Y, Version P Y := by
  let : Nonempty (Point n) := ⟨z⟩
  obtain ⟨Y,hm,hc,he⟩ := (path_fourth h).modification
  exact ⟨Y,hm,hc,he⟩

end FlagAreas.JacobiProcess
