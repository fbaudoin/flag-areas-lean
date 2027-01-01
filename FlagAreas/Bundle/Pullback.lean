module

public import FlagAreas.Bundle.Connection
public import FlagAreas.Area.Sums

/-! Connection in a pivot chart and the sign of the stochastic area form. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Bundle

variable {n : ℕ} {r : Fin n}
variable {A B D : Mat n} {U : Frame n}

open Complex

def differential (U : Frame n) (r : Fin n) (D : Mat n) : Mat n :=
  Matrix.of fun i j => (D i j - chart U r i j * D r j) / U r j

def base (r : Fin n) (Z H : Mat n) (j : Fin n) : ℝ :=
  (∑ i ∈ Finset.univ.erase r, conj (Z i j) * H i j).im /
    (1 + ∑ i ∈ Finset.univ.erase r, ‖Z i j‖ ^ 2)

theorem left_step (r j : Fin n) (Z W : Mat n) :
    Area.leftStep r j Z W = -base r Z (W-Z) j := by
  simp only [Area.leftStep,base,Matrix.sub_apply,neg_div]

theorem inner (h : InChart U r) (D : Mat n) (j : Fin n) :
    (weights U r j : ℂ) * (∑ i ∈ Finset.univ.erase r,
      conj (chart U r i j) * differential U r D i j) =
    (∑ i, conj (U i j) * D i j) - D r j / U r j := by
  have H : differential U r D r j = 0 := by simp [differential,pivot U r h]
  have R := Finset.sum_erase_add Finset.univ (fun i => conj (chart U r i j) * differential U r D i j) (Finset.mem_univ r)
  rw [H,mul_zero,add_zero] at R
  rw [R]
  have e : ∑ i, conj (U i j) * U i j = (1:ℂ) := by
    simpa using column_pair U j j
  conv_rhs => rhs; rw [← one_mul (D r j / U r j),← e,Finset.sum_mul]
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hw : (weights U r j : ℂ) = U r j * conj (U r j) := by
    simp [weights,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [hw,chart,differential,Matrix.of_apply,map_div₀]
  have hv := h j
  have hv' := (map_ne_zero (starRingEnd ℂ)).mpr hv
  field_simp

theorem decomposition (h : InChart U r) (D : Mat n) (j : Fin n) :
    eta U D j = (D r j / U r j).im + base r (chart U r) (differential U r D) j := by
  have H := congrArg Complex.im (inner h D j)
  rw [Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,Complex.ofReal_re,Complex.sub_im,weight_radius _ _ h] at H
  rw [eta_apply,base]
  unfold radiusSq at H
  rw [one_div,inv_mul_eq_div] at H
  linarith

open scoped Matrix.Norms.Operator

variable {F : ℝ → Frame n} {t : ℝ}

theorem chart_deriv (h : InChart (F t) r)
    (hd : HasDerivAt (fun v => (F v : Mat n)) D t) (i j : Fin n) :
    HasDerivAt (fun v => chart (F v) r i j) (differential (F t) r D i j) t := by
  have H := (entry_deriv hd i j).div (entry_deriv hd r j) (h j)
  convert H using 1
  · rfl
  simp only [differential,chart,Matrix.of_apply]
  have hv := h j
  field_simp

theorem angle_deriv (h : InChart (F t) r)
    (hd : HasDerivAt (fun v => (F v : Mat n)) D t) (j : Fin n) (a : ℝ) :
    HasDerivAt (fun v => localPhase a (F t r j) (F v r j))
      (eta (F t) D j - base r (chart (F t) r) (differential (F t) r D) j) t := by
  rw [decomposition h,add_sub_cancel_right]
  exact phase_deriv a (entry_deriv hd r j) (h j) (by simp [div_self (h j)])

end FlagAreas.Bundle
