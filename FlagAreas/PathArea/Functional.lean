module

public import FlagAreas.Symmetry.FlagLaw
public import FlagAreas.PathArea.Regular

/-! Reading an area from a flag path using only observations up to the given time. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open FlagAreas.Construction FlagAreas.Construction.Dyadic FlagAreas.Symmetry
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.PathArea

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n}
    {r : Fin n} {T : ℝ}

abbrev Paths (n : ℕ) := ℝ≥0 → FullFlag n
abbrev Selection (n : ℕ) := ℝ → Fin n → ℕ → ℕ

def coord (r : Fin n) (t : ℝ) (w : Paths n) : Mat n := (w t.toNNReal).chart r

theorem chart_meas (r i j : Fin n) : Measurable (fun W : FullFlag n => W.chart r i j) := by
  have hm : Measurable (fun Z : Uniqueness.Entries n => Z i j / Z r j) := by fun_prop
  intro B hB
  refine ⟨_,hm hB,?_⟩
  ext W
  simp [Symmetry.entries,chart]

theorem coord_meas (r : Fin n) (t : ℝ) (i j : Fin n) :
    Measurable (fun w : Paths n => coord r t w i j) :=
  (chart_meas r i j).comp (measurable_pi_apply _)

def raw (a : Selection n) (r : Fin n) (t : ℝ) (w : Paths n) : State n :=
  WithLp.toLp 2 (fun j => limUnder atTop (fun k => chartSum r j (coord r) t (a t j k) w))

def area (a : Selection n) (r : Fin n) (t : ℝ) (w : Paths n) : State n :=
  version (fun u => raw a r u w) (max t 0)

theorem raw_meas (a : Selection n) (r : Fin n) (t : ℝ) : Measurable (raw a r t) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp
  apply Measurable.of_eval
  intro j
  exact (StronglyMeasurable.limUnder (l := atTop) fun k =>
    (partitionSum_measurable 0 r j (coord_meas r) (Mesh.uniform t) (a t j k)
      ).stronglyMeasurable).measurable

theorem area_meas (a : Selection n) (r : Fin n) (t : ℝ) : Measurable (area a r t) :=
  measurable_version (X := raw a r) (fun u _ => raw_meas a r u) (le_max_right t 0)

theorem raw_depends (a : Selection n) (r : Fin n) (ht : 0 ≤ T)
    {v w : Paths n} (h : ∀ s : ℝ≥0, s ≤ T → v s = w s) : raw a r T v = raw a r T w := by
  have he (j : Fin n) (k : ℕ) : chartSum r j (coord r) T k v =
      chartSum r j (coord r) T k w := by
    exact partitionSum_congr 0 (Z := fun u _ => coord r u v) (W := fun u _ => coord r u w)
      (Mesh.uniform T) ht r j k () (fun s hs => by
        unfold coord
        rw [h _ (by rw [Real.coe_toNNReal _ hs.1]; exact hs.2)])
  simp only [raw,he]

theorem area_depends (a : Selection n) (r : Fin n) (ht : 0 ≤ T)
    {v w : Paths n} (h : ∀ s : ℝ≥0, s ≤ T → v s = w s) : area a r T v = area a r T w := by
  have he (k : ℕ) : raw a r (sample k T) v = raw a r (sample k T) w :=
    raw_depends a r (sample_bounds k ht).1.1 fun u hu =>
      h _ (hu.trans (sample_bounds k ht).1.2)
  simp only [area,version,max_eq_left ht,he]

theorem area_adapted (a : Selection n) (r : Fin n) (p : ContinuousFrame P ℱ U)
    (t : ℝ≥0) : Measurable[ℱ t] (fun x => area a r t (flagPath U x)) := by
  let Z (x : Ω) (u : ℝ≥0) := flagPath U x (min u t)
  have he (x : Ω) : area a r t (flagPath U x) = area a r t (Z x) :=
    area_depends a r t.val_nonneg (fun s hs => by
      unfold Z
      rw [min_eq_left (show s ≤ t from hs)])
  simp_rw [he]
  refine (area_meas a r t).comp (show Measurable[ℱ t] Z from ?_)
  have hc (u : ℝ≥0) : Measurable[ℱ t] (projection U (min u t : ℝ≥0)) := by
    have H := flag_adapted p (s := ↑(min u t)) (min u t).val_nonneg
    rw [Real.toNNReal_coe] at H
    exact H.mono (ℱ.mono (min_le_right _ _)) le_rfl
  let _ := ℱ t
  exact Measurable.of_eval hc

omit m in
theorem sum_flag (U : ℝ → Ω → Frame n) (r j : Fin n) (ht : 0 ≤ T)
    (M : Mesh T) (a : ℝ) (k : ℕ) (x : Ω) :
    partitionSum a r j (coord r) M k (flagPath U x) =
      partitionSum a r j (flagCoordinates (projection U) r) M k x := by
  exact partitionSum_congr a (Z := fun u y => coord r u (flagPath U y))
    M ht r j k x (fun u hu => by
      simp only [coord,flagPath,Real.coe_toNNReal _ hu.1,flagCoordinates])

end FlagAreas.PathArea
