module

public import FlagAreas.Pinned.Path

/-! Agreement at the midpoint and gluing the two lifts. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Pinned

open FlagAreas.Period ProbabilityTheory

variable {n : ℕ} {x y v : Coord n} {b t ε : ℝ}

open Geometry Loop Construction
open scoped NNReal Matrix.Norms.Operator

variable {z : Row n}

abbrev SamplePair (n : ℕ) := Joined n (Path n)

def loop (t s : ℝ) (w : SamplePair n) : Row n :=
  if s ≤ t then (w.2.1 s).1 else (w.2.2 (t+t-s)).1

def number (t : ℝ) (w : SamplePair n) := winding (endpoint t) w.2

def angle (t s : ℝ) (w : SamplePair n) : State n :=
  if s ≤ t then (w.2.1 s).2 else (w.2.2 (t+t-s)).2 + radians (grid (number t w))

variable {w : SamplePair n}

def Match (z : Row n) (t : ℝ) (w : SamplePair n) :=
  Good z w.2.1 ∧ project (endpoint t w.2.1) = w.1 ∧
  Good z w.2.2 ∧ project (endpoint t w.2.2) = w.1

theorem loop_meas (t s : ℝ) : Measurable (loop (n := n) t s) := by
  unfold loop
  split
  · exact ((ContinuousMap.measurable_eval _).comp measurable_snd.fst).fst
  · exact ((ContinuousMap.measurable_eval _).comp measurable_snd.snd).fst

theorem recover (hne : ∀ j, z j ≠ 0) {γ : Path n} (hg : Good z γ) (t : ℝ) :
    restore z ((project (endpoint t γ)).1,Period.repr (project (endpoint t γ)).2) = (γ t).1 := by
  have he := step_eq (a := (γ t).2) (w := (γ t).1) hne
    (fun j => ⟨hg.2.2 t j,(hg.2.1 t).2 j⟩)
  have h := repr_index (revolutions (γ t).2)
  rw [← eq_sub_iff_add_eq.mpr h] at he
  exact (congrArg (fun v => restore z (masses (γ t).1,v)) he.symm).trans (restore_step hne _)

theorem meet (hne : ∀ j, z j ≠ 0) (h : Match z t w) :
    (w.2.1 t).1 = (w.2.2 t).1 := by
  rw [← recover hne h.1,← recover hne h.2.2.1,h.2.1,h.2.2.2]

theorem meet_angle (h : Match z t w) :
    (w.2.1 t).2 = (w.2.2 t).2 + radians (grid (number t w)) := by
  let a := revolutions (w.2.1 t).2
  let c := revolutions (w.2.2 t).2
  have he : wrap a = wrap c := congrArg Prod.snd (h.2.1.trans h.2.2.2.symm)
  have H := repr_index a
  rw [he,eq_sub_iff_add_eq.mpr (repr_index c)] at H
  have hv : a = c + grid (number t w) := by
    have hu : grid (number t w) = grid (index a) - grid (index c) := by
      ext i
      simp [number,winding,endpoint,a,c,Period.grid]
    rw [hu]
    exact H.symm.trans (by abel)
  have e := congrArg radians hv
  have hrv (v : State n) : radians (revolutions v) = v := by
    ext i
    simp [radians,revolutions,smul_eq_mul,← mul_assoc,Real.pi_ne_zero]
  have hr (u v : Coord n) : radians (u+v) = radians u + radians v := by simp [radians,smul_add]
  unfold a c at e
  rwa [hr,hrv,hrv] at e

theorem loop_cont (hne : ∀ j, z j ≠ 0) (h : Match z t w) :
    Continuous (fun s => loop t s w) := by
  refine Continuous.if_le (w.2.1.continuous.fst)
    (w.2.2.continuous.fst.comp (continuous_const.sub continuous_id))
    continuous_id continuous_const ?_
  intro s hs
  change s = t at hs
  simpa [hs] using meet hne h

theorem angle_cont (h : Match z t w) : Continuous (fun s => angle t s w) := by
  refine Continuous.if_le (w.2.1.continuous.snd)
    ((w.2.2.continuous.snd.comp (continuous_const.sub continuous_id)).add continuous_const)
    continuous_id continuous_const ?_
  intro s hs
  change s = t at hs
  simpa [hs] using meet_angle h

theorem valid_shift {p : Row n × State n} (hp : valid z p) (k : WindingIndex n) :
    valid z (p.1,p.2 + radians (grid k)) := by
  refine ⟨hp.1,fun j => ?_⟩
  have he : Complex.exp (↑(radians (grid k) j) * Complex.I) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (k j) using 2
    simp [radians,Period.grid,smul_eq_mul]
    ring
  change _ * Complex.exp (↑(Complex.arg (z j) + (p.2 j + radians (grid k) j)) * Complex.I) = _
  rw [← add_assoc,Complex.ofReal_add,add_mul,Complex.exp_add,he,mul_one]
  exact hp.2 j

theorem loop_valid (h : Match z t w) (s : ℝ) :
    valid z (loop t s w,angle t s w) ∧ regular (loop t s w,angle t s w) := by
  unfold loop angle
  split
  · exact ⟨h.1.2.1 s,h.1.2.2 s⟩
  · exact ⟨valid_shift (h.2.2.1.2.1 _) _,h.2.2.1.2.2 _⟩

theorem loop_wind (ht : 0 < t) (hne : ∀ j, z j ≠ 0) (h : Match z t w) :
    wind (loop t) (t+t) w = radians (grid (number t w)) := by
  ext i
  let L (s : ℝ) : ℂ := ↑(Real.log ‖loop t s w i‖) +
    ↑(Complex.arg (z i) + angle t s w i) * Complex.I
  have hL : Continuous L := by
    have hc : Continuous (fun s => loop t s w i) := (continuous_apply i).comp (loop_cont hne h)
    have ha : Continuous (fun s => angle t s w i) := by
      exact (continuous_apply i).comp ((coords_cont n).comp (angle_cont h))
    exact (hc.norm.log (fun s => norm_ne_zero_iff.mpr ((loop_valid h s).2 i))).ofReal.add
      ((continuous_const.add ha).ofReal.mul continuous_const)
  have he (s : ℝ) : Complex.exp (L s) = loop t s w i := by
    unfold L
    rw [Complex.exp_add,← Complex.ofReal_exp,
      Real.exp_log (norm_pos_iff.mpr ((loop_valid h s).2 i))]
    exact (loop_valid h s).1.2 i
  have h₀ : angle t 0 w = 0 := by simp [angle,ht.le,h.1.1]
  have h₁ : angle t (t+t) w = radians (grid (number t w)) := by
    simp [angle,not_le.mpr (lt_add_of_pos_right t ht),h.2.2.1.1]
  change increment (fun s => loop t s w i) (max (t+t) 0) = _
  rw [max_eq_left (add_pos ht ht).le,increment_eq (add_pos ht ht).le hL.continuousOn (fun s _ => he s)]
  simp [L,h₀,h₁]

end FlagAreas.Pinned
