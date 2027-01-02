module

public import FlagAreas.SimplexJacobi.Polynomial

/-! Dirichlet moments and their first-order recurrence. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}


def mass (u : Shape n) (p : Index n) :=
  (∏ i, rising (u i).val (p i)) / rising (sum u) (degree p)

theorem mass_pos (u : Shape (n+1)) (p : Index (n+1)) : 0 < mass u p :=
  div_pos (Finset.prod_pos fun i _ => rising_pos (u i).property _) (rising_pos (sum_pos u) _)

theorem mixed {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k l : ℕ) :
    pair a b (fun z => z^k * (1-z)^l) / beta a b =
      rising a k * rising b l / rising (a+b) (k+l) := by
  have E := shift_right a b (fun z => z^k) l
  conv_lhs at E => arg 3; ext z; rw [mul_comm]
  rw [E,beta_moment ha (by positivity),beta_symm a (b+l),beta_rising hb ha,
    beta_symm b a,add_comm b a,add_comm k l,rising_sum,add_assoc]
  have H := beta_pos ha hb
  have H₁ := rising_pos (add_pos ha hb) l
  have H₂ := rising_pos (add_pos ha (show 0 < b + l by positivity)) k
  field_simp

theorem moment (u : Shape (n+1)) (p : Index (n+1)) : avg u (power p) = mass u p := by
  induction n with
  | zero =>
    have H := rising_pos (u 0).property (p 0)
    simp [avg,distLaw,power,mass,sum,degree,H.ne']
  | succ n ih =>
    rw [split_avg u (by unfold power; fun_prop) (fun z => z^(p 0) * (1-z)^degree (rest p))
      (power (rest p)) (fun z x _ _ => power_split p z x),mixed (first_pos u) (last_pos u),ih,
      mass,mass,degree_cons p,sum_eq]
    conv_rhs => lhs;rw [Fin.prod_univ_succ]
    have H := rising_pos (last_pos u) (degree (rest p))
    change _ = (rising (first u) (p 0) * ∏ i, rising ((rest u) i).val (rest p i)) / _
    unfold first last at *
    field_simp


theorem mass_raise (u : Shape n) (p : Index n) (i : Fin n) :
    mass u (raiseIdx p i) = mass u p * ((u i).val + p i) / (sum u + degree p) := by
  let G (q : Index n) (j : Fin n) := rising (u j).val (q j)
  have he : (∏ j, G (raiseIdx p i) j) = (∏ j, G p j) * ((u i).val + p i) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul Finset.univ (G p) (Finset.mem_univ i)]
    have hh : (∏ j ∈ Finset.univ.erase i, G (raiseIdx p i) j) =
        ∏ j ∈ Finset.univ.erase i, G p j :=
      Finset.prod_congr rfl fun j hj => by simp [G,raiseIdx,(Finset.mem_erase.mp hj).1]
    rw [hh]
    simp only [G,raiseIdx,↓reduceIte,rising_end]
    ring
  unfold G at he
  unfold mass
  rw [he,degree_raise,rising_end]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem lower_balance (u : Shape (n+1)) (p : Index (n+1)) {i : Fin (n+1)} (hi : p i ≠ 0) :
    ((u i).val + p i - 1) * mass u (lower p i) =
      (sum u + degree p - 1) * mass u p := by
  have H := mass_raise u (lower p i) i
  rw [raise_lower _ _ hi] at H
  have hs := sum_pos u
  have K := (eq_div_iff (by positivity)).mp H
  rw [← degree_lower p hi]
  have E : p i = lower p i i + 1 := by simp [lower];omega
  rw [E]
  push_cast
  rw [← add_assoc,add_sub_cancel_right,← add_assoc,add_sub_cancel_right]
  exact (mul_comm _ _).trans (K.symm.trans (mul_comm _ _))

end FlagAreas.SimplexJacobi
