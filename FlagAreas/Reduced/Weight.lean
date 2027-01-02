module

public import FlagAreas.Reduced.Coordinates

/-! The gamma-normalized density and its stick-breaking Jacobian. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral FlagAreas.SimplexJacobi

@[expose] public noncomputable section

namespace FlagAreas.Reduced

open FlagAreas.Koornwinder (rest)
variable {n : ℕ} {u : Shape (n+1)} {x : Coord n}


def constant (u : Shape n) := Real.Gamma (sum u) / ∏ i, Real.Gamma (u i).val

def exponents (u : Shape n) : Coord n := fun i => (u i).val - 1

def weight (u : Shape (n+1)) (x : Coord n) := constant u * mon (exponents u) (lift x)

theorem weight_eq (u : Shape (n+1)) (x : Coord n) :
    weight u x = (Real.Gamma (sum u) / ∏ i, Real.Gamma (u i).val) *
      ((∏ i : Fin n, x i ^ ((u i.castSucc).val - 1)) *
        (1 - ∑ i, x i) ^ ((u (Fin.last n)).val - 1)) := by
  rw [weight,mon,Fin.prod_univ_castSucc,constant]
  simp [exponents]

theorem constant_pos (u : Shape (n+1)) : 0 < constant u :=
  div_pos (Gamma_pos_of_pos (sum_pos u))
    (Finset.prod_pos fun i _ => Gamma_pos_of_pos (u i).property)

theorem weight_pos (u : Shape (n+1)) (hx : x ∈ region n) : 0 < weight u x :=
  mul_pos (constant_pos u)
    (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (((mem_region x).mp hx).1 i) _)

@[fun_prop] theorem weight_meas (u : Shape (n+1)) : Measurable (weight u) := by
  unfold weight mon
  fun_prop

theorem constant_step (u : Shape (n+2)) :
    constant u = constant (rest u) / beta (first u) (last u) := by
  have h := (Gamma_pos_of_pos (last_pos u)).ne'
  rw [constant,constant,sum_eq,Fin.prod_univ_succ,beta]
  change Real.Gamma (first u + last u) / (Real.Gamma (first u) *
    ∏ j, Real.Gamma ((rest u) j).val) = Real.Gamma (last u) / _ / _
  field_simp

theorem weight_step (u : Shape (n+2)) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (hx : x ∈ region n) :
    (1-z)^n * weight u (join z ((1-z) • x)) =
      (Jacobi.density (first u) (last u) z / beta (first u) (last u)) * weight (rest u) x := by
  have h := sub_pos.mpr hz.2
  have he : ∑ i : Fin (n+1), exponents u i.succ = last u - ((n:ℝ)+1) := by
    simp [exponents,Finset.sum_sub_distrib,last,sum,rest]
  have hp : (1-z)^n * (1-z)^(last u - ((n:ℝ)+1)) = (1-z)^(last u - 1) := by
    rw [← Real.rpow_natCast,← Real.rpow_add h]
    ring_nf
  rw [weight,weight,lift_join,mon_split (exponents u) (z := (z,lift x)) hz ((mem_region x).mp hx),
    he,constant_step,Jacobi.density,← hp]
  change _ * (_ * (z ^ (first u - 1) * _ * mon (exponents (rest u)) (lift x))) = _
  ring

end FlagAreas.Reduced
