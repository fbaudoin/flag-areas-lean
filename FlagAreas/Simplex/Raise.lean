module

public import FlagAreas.Simplex.Measure

/-! Raising one exponent in a Dirichlet moment. -/

open Filter Topology MeasureTheory Set Real
open FlagAreas.Endpoint

@[expose] public noncomputable section

namespace FlagAreas.Dirichlet

variable {n : ℕ}

variable (u : Coord n) (k : Index n) (i : Fin n)

def raiseIdx (k : Index n) (i : Fin n) : Index n :=
  fun j => k j + if j = i then 1 else 0

theorem degree_raise : degree (raiseIdx k i) = degree k + 1 := by
  simp [degree,raiseIdx,Finset.sum_add_distrib]

theorem power_raise (x : Coord n) : power (raiseIdx k i) x = power k x * x i := by
  simp only [power,raiseIdx,pow_add,Finset.prod_mul_distrib]
  simp

theorem shift_total : total (shifted u k) = total (params u) + degree k := by
  simp [total,shifted,params,degree,Finset.sum_add_distrib,add_assoc]

theorem shift_total_pos (i : Fin n) : 0 < total (shifted u k) := by
  have hn := Fin.pos i
  exact total_pos hn fun j => by unfold shifted; positivity

theorem mass_raise :
    mass u (raiseIdx k i) = mass u k * (1 + |u i| + k i) / total (shifted u k) := by
  let G (l : Index n) (j : Fin n) := Gamma (1 + shifted u l j)
  have he : (∏ j, G (raiseIdx k i) j) = (∏ j, G k j) * (1 + |u i| + k i) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul Finset.univ (G k) (Finset.mem_univ i)]
    have hh : (∏ j ∈ Finset.univ.erase i, G (raiseIdx k i) j) =
        ∏ j ∈ Finset.univ.erase i, G k j :=
      Finset.prod_congr rfl fun j hj => by simp [G,shifted,raiseIdx,(Finset.mem_erase.mp hj).1]
    rw [hh]
    have hi : G (raiseIdx k i) i = (1 + |u i| + k i) * G k i := by
      simp only [G,shifted,raiseIdx,↓reduceIte,Nat.cast_add,Nat.cast_one,← add_assoc]
      rw [Real.Gamma_add_one (by positivity : 1+|u i|+(k i:ℝ) ≠ 0)]
    rw [hi]
    ring
  have ht : total (shifted u (raiseIdx k i)) = total (shifted u k) + 1 := by
    rw [shift_total,shift_total,degree_raise]
    push_cast
    ring
  unfold G at he
  unfold mass normConst
  rw [he,ht,
    Real.Gamma_add_one (shift_total_pos u k i).ne']
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring


theorem raise_lower (h : k i ≠ 0) : raiseIdx (lower k i) i = k := by
  ext j
  by_cases hj : j = i
  · subst j; simp [raiseIdx,lower]; omega
  · simp [raiseIdx,lower,hj]

theorem balance :
    gain u k i * mass u (lower k i) =
      2 * k i * (total (shifted u k)-1) * mass u k := by
  by_cases hi : k i = 0
  · simp [gain,hi]
  generalize he : lower k i = l
  have hh : k = raiseIdx l i := by rw [← he,raise_lower k i hi]
  rw [hh,mass_raise,shift_total,degree_raise]
  rw [shift_total]
  have hp := shift_total_pos u l i
  rw [shift_total] at hp
  simp only [gain,raiseIdx,↓reduceIte,Nat.cast_add,Nat.cast_one]
  field_simp
  ring


theorem loss_total (d : ℕ) :
    loss u d = 2 * d * (total (params u) + d - 1) := by
  unfold loss total params
  ring

theorem stationary :
    (∑ j, gain u k j * mass u (lower k j)) = loss u (degree k) * mass u k := by
  simp_rw [balance,shift_total]
  rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum,loss_total]
  simp [degree]

theorem invariant (μ : Measure (Coord n)) (h : Reference μ) (hn : 0 < n) :
    System u 0 (fun l _ => ↑(∫ y, power l y ∂law u μ)) := by
  intro l t _
  have E := congrArg Complex.ofReal (stationary u l)
  simp only [Complex.ofReal_sum,Complex.ofReal_mul] at E
  have he : (∑ j, (mass u (lower l j) : ℂ) * ↑(gain u l j)) =
      (mass u l : ℂ) * ↑(loss u (degree l)) := by
    simpa only [mul_comm] using E
  simp only [rhs,Reference.moment u _ h hn,zero_add,he,sub_self]
  exact (hasDerivAt_const _ _).hasDerivWithinAt

end FlagAreas.Dirichlet
