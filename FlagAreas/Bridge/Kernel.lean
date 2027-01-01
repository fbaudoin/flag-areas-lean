module

public import FlagAreas.Spectral.Closed
public import FlagAreas.Simplex.Formula

/-! Symmetric Fourier kernels relative to the common simplex measure. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Bridge

variable {n : ℕ} {u x y : Coord n} {r b t s : ℝ}

def joint (u x y : Coord n) (r t : ℝ) :=
  Real.exp (-r*t) * radialWeight u x * radialWeight u y *
    transition u x y t / normConst (params u)

def ratio (u x y : Coord n) (r t : ℝ) := joint u x y r t / joint 0 x y 0 t

theorem joint_symm (u x y : Coord n) (r t : ℝ) : joint u x y r t = joint u y x r t := by
  rw [joint,joint,transition_symm]
  ring

theorem ratio_symm (u x y : Coord n) (r t : ℝ) : ratio u x y r t = ratio u y x r t := by
  rw [ratio,ratio,joint_symm,joint_symm (0 : Coord n) x y]

theorem radial_pos (u : Coord n) (hx : inside x) : 0 < radialWeight u x :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx.1 i) _

theorem joint_pos (hn : 2 ≤ n) (u : Coord n) (hx : inside x) (hy : inside y) (r : ℝ)
    (ht : 0 < t) : 0 < joint u x y r t :=
  div_pos (mul_pos (mul_pos (mul_pos (Real.exp_pos _) (radial_pos u hx))
    (radial_pos u hy)) (transition_pos hn u hx.simplex hy.simplex ht)) (base_pos u (by omega))

theorem radial_square (u : Coord n) (hx : inside x) :
    radialWeight u x * radialWeight u x = mon (params u) x := by
  rw [radialWeight,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [← Real.rpow_add (hx.1 j),add_halves];rfl

theorem radial_zero (x : Coord n) : radialWeight 0 x = 1 := by simp [radialWeight]

theorem joint_zero (x y : Coord n) (t : ℝ) :
    joint 0 x y 0 t = transition 0 x y t / normConst (params (0 : Coord n)) := by
  simp [joint,radial_zero]

theorem formula_eq {Q R : ℝ → ProbabilityMeasure (Coord n)}
    (h : JacobiLaw u x Q) (g : JacobiLaw 0 x R) (hn : 0 < n)
    (hx : inside x) (hy : inside y) (ht : 0 < t) (r : ℝ) :
    formula u x r t Q R y = ratio u x y r t := by
  have E : (∏ j, (x j / y j) ^ (|u j| / 2)) = radialWeight u x / radialWeight u y := by
    simp_rw [fun j => Real.div_rpow (hx.1 j).le (hy.1 j).le (z := |u j| / 2)]
    rw [Finset.prod_div_distrib];rfl
  rw [formula,E,expansion h hn hx.simplex hy.simplex ht,expansion g hn hx.simplex hy.simplex ht,
    weight,weight,← radial_square u hy,← radial_square 0 hy,radial_zero,ratio,joint_zero,joint]
  have h₁ := radial_pos u hy
  have h₂ := base_pos u hn
  have h₃ := base_pos (0 : Coord n) hn
  have h₅ : 0 < transition 0 x y t := by
    rw [← expansion g hn hx.simplex hy.simplex ht]
    exact q_pos g hn hx.simplex ht hy.simplex
  field_simp

theorem joint_semigroup {μ : Measure (Coord n)} (ref : Reference μ)
    (hn : 2 ≤ n) (u : Coord n) (hx : Simplex x) (hy : Simplex y)
    (r : ℝ) (ht : 0 < t) (hs : 0 < s) :
    ∫ z, joint u x z r t * joint u z y r s ∂μ = joint u x y r (t+s) := by
  rw [joint,← closed_semigroup ref hn u hx hy ht hs,
    law,integral_withDensity_eq_integral_toReal_smul (weight_meas u).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_const_mul,← integral_div]
  apply integral_congr_ae
  filter_upwards [ref.support] with z hz
  rw [ENNReal.toReal_ofReal (weight_pos u (by omega) hz).le,smul_eq_mul,weight,← radial_square u hz,
    joint,joint,mul_add,Real.exp_add]
  ring

end FlagAreas.Bridge
