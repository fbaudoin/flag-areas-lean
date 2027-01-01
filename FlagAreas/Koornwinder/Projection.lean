module

public import FlagAreas.Koornwinder.Reconstruction

/-! Identification of the spectral projections with the Koornwinder degree spaces. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Koornwinder

open FlagAreas.Jacobi

variable {n d m k : ℕ}

variable {u x : Coord (n+1)} {τ : Index n} {f g : Coord (n+1) → ℝ}

def component (u : Coord (n+1)) (τ : Index n) (f : Coord (n+1) → ℝ) :=
  avg u (fun x => raw u τ x * f x)

theorem component_add (u : Coord (n+1)) (τ : Index n) (hf : Continuous f) (hg : Continuous g) :
    component u τ (fun z => f z + g z) = component u τ f + component u τ g := by
  unfold component avg
  simp_rw [mul_add]
  exact integral_add (compact_int ((raw_cont u τ).mul hf) (support u))
    (compact_int ((raw_cont u τ).mul hg) (support u))

theorem component_scale (u : Coord (n+1)) (τ : Index n) (c : ℝ) (f : Coord (n+1) → ℝ) :
    component u τ (fun z => c * f z) = c * component u τ f := by
  unfold component avg
  simp_rw [mul_left_comm _ c,integral_const_mul]

theorem component_zero (u : Coord (n+1)) (hf : Poly d f) (h : d < degree τ) :
    component u τ f = 0 := by
  induction hf with
  | mon p hp => exact coefficient_zero _ _ _ (hp.trans_lt h)
  | add h k ih ik => rw [component_add _ _ h.continuous k.continuous,ih,ik,add_zero]
  | scale c _ ih => rw [component_scale,ih,mul_zero]

theorem poly_expansion (u : Coord (n+1)) (hf : Poly d f) (hx : Simplex x) :
    ∑ τ ∈ indices n d, raw u τ x / normSq u τ * component u τ f = f x := by
  apply Spectral.extend (reference n) (Nat.succ_pos n) hx
    (f := fun z => ∑ τ ∈ indices n d, raw u τ z / normSq u τ * component u τ f)
    (Continuous.continuousOn (by fun_prop)) hf.continuous.continuousOn
  intro z hz
  induction hf with
  | mon p hp => exact reconstruction u p hz hp
  | add h k ih ik =>
    simp_rw [component_add _ _ h.continuous k.continuous,mul_add,Finset.sum_add_distrib,ih,ik]
  | scale c _ ih =>
    simp_rw [component_scale,mul_left_comm _ c,← Finset.mul_sum,ih]

theorem component_block (u : Coord (n+1)) (τ : Index n) (x : Coord (n+1)) (d : ℕ) :
    component u τ (fun y => block u x y d) = project (base n) u d (raw u τ) x := by
  unfold component avg project distLaw
  simp_rw [mul_comm (raw u τ _)]

theorem project_raw (hn : 0 < n) (u : Coord (n+1)) (τ : Index n) (hx : Simplex x) (d : ℕ) :
    project (base n) u d (raw u τ) x = if degree τ = d then raw u τ x else 0 := by
  have hn' : 2 ≤ n+1 := by omega
  rcases lt_trichotomy (degree τ) d with h|h|h
  · rw [ite_eq_right h.ne]
    exact Poly.project_zero (reference n) hn' u hx (raw_poly u τ) h
  · subst d
    rw [ite_eq_left rfl]
    have H := Poly.recover_poly (reference n) hn' u hx (raw_poly u τ)
    rw [Finset.sum_range_succ,Finset.sum_eq_zero,zero_add] at H
    · exact H
    intro i hi
    rw [← component_block]
    exact component_zero u (block_poly _ _ _) (Finset.mem_range.mp hi)
  · rw [ite_eq_right h.ne',← component_block]
    exact component_zero u (block_poly _ _ _) h

theorem addition (hn : 0 < n) (u : Coord (n+1)) {y : Coord (n+1)}
    (hx : Simplex x) (hy : Simplex y) (d : ℕ) :
    block u x y d = ∑ τ ∈ level n d, normalized u τ x * normalized u τ y := by
  have H := poly_expansion u (block_poly u x d) hy
  simp_rw [component_block,project_raw hn u _ hx] at H
  rw [← H,level,Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split
  · rw [normalized,normalized,div_mul_div_comm,Real.mul_self_sqrt (normSq_pos _ _).le]
    ring
  · rw [mul_zero]

end FlagAreas.Koornwinder
