module

public import FlagAreas.Bridge.Turns
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Gaussian summability and Fourier coordinates for the torus of turns. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Period

variable {n : ℕ} {x y : Coord n} {b t : ℝ}

abbrev WindingIndex (n : ℕ) := Fin n → ℤ

abbrev Torus (n : ℕ) := UnitAddTorus (Fin n)

def grid (k : WindingIndex n) : Coord n := fun i => k i

def frequency (k : WindingIndex n) : State n := WithLp.toLp 2 (grid k)

def wrap (x : Coord n) : Torus n := fun i => (x i : AddCircle (1:ℝ))

theorem wrap_cont (n : ℕ) : Continuous (wrap (n := n)) := by
  unfold wrap
  fun_prop

theorem character (k : WindingIndex n) (x : Coord n) :
    mFourier k (wrap x) = Complex.exp (↑(inner ℝ (radians x) (frequency k)) * Complex.I) := by
  simp only [mFourier,ContinuousMap.coe_mk,wrap,AddCircle.fourier_coe_apply,← Complex.exp_sum]
  congr 1
  simp only [PiLp.inner_apply,radians,frequency,grid,PiLp.smul_apply,
    smul_eq_mul,RCLike.inner_apply,conj_trivial]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem scalar_sum {c : ℝ} (hc : 0 < c) : Summable (fun k : ℤ => Real.exp (-c * (k:ℝ)^2)) := by
  have H : Summable (fun k : ℕ => Real.exp (-c * (k:ℝ)^2)) := by
    refine Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) ?_
      (summable_geometric_of_lt_one (Real.exp_pos (-c)).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)))
    intro k
    rw [← Real.exp_natCast_mul,Real.exp_le_exp]
    have h : (k:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) k
    nlinarith
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using H,by simpa using H⟩

theorem grid_sum (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun k : WindingIndex n => ∏ i, Real.exp (-c * (k i : ℝ)^2)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    apply (Fin.consEquiv (n := n) (fun _ => ℤ)).summable_iff.mp
    have H := (scalar_sum hc).mul_of_nonneg ih (fun _ => (Real.exp_pos _).le)
      (fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    exact H.congr fun k => by simp [Fin.prod_univ_succ,Fin.consEquiv]

theorem envelope_sum (n : ℕ) (hb : b ≠ 0) (ht : 0 < t) :
    Summable (fun k : WindingIndex n => Winding.envelope b t (frequency k)) := by
  refine (grid_sum n (show 0 < t * min 1 (b^2) / 2 by positivity)).congr fun k => ?_
  rw [← Real.exp_sum,Winding.envelope,Berger.floorRate,← Finset.mul_sum]
  simp only [frequency,grid]
  ring_nf

theorem phi_sum (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (hy : inside y) :
    Summable (fun k : WindingIndex n => phi b t x y (frequency k)) :=
  .of_norm_bounded (envelope_sum n hb ht) fun _ => phi_bound hn hx hy ht b _

end FlagAreas.Period
