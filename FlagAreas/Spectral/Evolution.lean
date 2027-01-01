module

public import FlagAreas.Spectral.Block

/-! Spectral solution of the finite triangular evolution. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet

@[expose] public noncomputable section

namespace FlagAreas.Spectral

variable {n : ℕ} {u x y : Coord n} {a t : ℝ} {d i : ℕ}

def term (u x y : Coord n) (i : ℕ) (t : ℝ) :=
  block u x y i * Real.exp (-loss u i * t)

def finite (u x y : Coord n) (d : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range (d+1), factor (total (params u)) d i * term u x y i t

theorem finite_zero (u x y : Coord n) (hn : 0 < n) (t : ℝ) : finite u x y 0 t = 1 := by
  simp [finite,term,block_zero u x y hn,loss]

theorem finite_initial (u x y : Coord n) (hn : 0 < n) (d : ℕ) :
    finite u x y d 0 = kernel u d y x := by
  simpa [finite,term,kernel_symm u x y d] using recover u x y hn d

theorem finite_extra (u x y : Coord n) (d : ℕ) (t : ℝ) :
    finite u x y d t = ∑ i ∈ Finset.range (d+1+1),
      factor (total (params u)) d i * term u x y i t := by
  rw [Finset.sum_range_succ,factor_vanish _ (Nat.lt_succ_self _),zero_mul,add_zero]
  rfl

theorem finite_cascade (u x y : Coord n) (hn : 0 < n) :
    Cascade (loss u) (finite u x y) := by
  intro d t _
  let a := total (params u)
  have he (i : ℕ) : HasDerivWithinAt (fun s => factor a (d+1) i * term u x y i s)
      (loss u (d+1) * (factor a d i * term u x y i t - factor a (d+1) i * term u x y i t))
      (Ici 0) t := by
    have H := factor_step (one_le_total u hn) d i
    rw [← loss_eq,← loss_eq] at H
    change loss u (d+1) * factor a d i =
      (loss u (d+1) - loss u i) * factor a (d+1) i at H
    convert (((((hasDerivAt_id' t).const_mul (-loss u i)).exp.const_mul
      (block u x y i)).const_mul (factor a (d+1) i)).hasDerivWithinAt) using 1
    · rfl
    unfold term
    linear_combination (block u x y i * Real.exp (-loss u i * t)) * H
  rw [finite_extra u x y d t]
  unfold finite
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  exact HasDerivWithinAt.fun_sum fun i _ => he i

variable {Q : ℝ → ProbabilityMeasure (Coord n)}

theorem finite_eq (h : JacobiLaw u x Q) (hn : 0 < n) (hy : Simplex y)
    (d : ℕ) (ht : 0 ≤ t) : finite u x y d t = approx u Q y d t := by
  induction d generalizing t with
  | zero => rw [finite_zero u x y hn,approx_zero y h hn ht]
  | succ d ih =>
    have H := finite_cascade u x y hn d
    have K := approx_deriv y d h hn hy
    have he := (finite_initial u x y hn (d+1)).trans (approx_initial y _ h).symm
    apply le_antisymm
    · exact scalar_compare (loss u (d+1)) H K he.le (fun s hs => by rw [ih hs];ring_nf;exact le_rfl) ht
    · exact scalar_compare (loss u (d+1)) K H he.ge (fun s hs => by rw [ih hs];ring_nf;exact le_rfl) ht

end FlagAreas.Spectral
