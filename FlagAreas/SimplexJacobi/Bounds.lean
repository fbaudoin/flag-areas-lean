module

public import FlagAreas.SimplexJacobi.Multiplier

/-! Bounds uniform in space for small and large Dirichlet shapes. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}



def size (u : Shape n) := sum u + 2 + ∑ i, (u i).val⁻¹

theorem size_ge (u : Shape (n+1)) : sum u + 2 ≤ size u :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (inv_pos.mpr (u i).property).le)

theorem size_one (u : Shape (n+1)) : 1 ≤ size u := by linarith [sum_pos u,size_ge u]

theorem size_inv (u : Shape (n+1)) (i : Fin (n+1)) : (u i).val⁻¹ ≤ size u := by
  apply le_trans (Finset.single_le_sum (f := fun j => (u j).val⁻¹)
    (fun j _ => (inv_pos.mpr (u j).property).le) (Finset.mem_univ i))
  exact le_add_of_nonneg_left (by linarith [sum_pos u])

theorem mass_zero (u : Shape (n+1)) : mass u 0 = 1 := by
  rw [← moment]
  simp [avg,power]

theorem mass_lower (u : Shape (n+1)) (p : Index (n+1)) {D : ℝ} (hD : size u + degree p ≤ D) :
    1 ≤ (D^2)^degree p * mass u p := by
  induction p using (measure degree).wf.induction with
  | h p ih =>
    by_cases hz : p = 0
    · simp [hz,mass_zero,degree]
    obtain ⟨i,hi⟩ : ∃ i, p i ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    let l := lower p i
    have hh : p = raiseIdx l i := (raise_lower p i hi).symm
    rw [hh,degree_raise,Nat.cast_add,Nat.cast_one] at hD
    have hd : 0 ≤ D := by linarith [size_one u,Nat.cast_nonneg (α := ℝ) (degree l)]
    have hl := ih l (lower_degree hi) (by linarith)
    rw [hh,degree_raise,pow_succ,mass_raise,mul_assoc]
    apply hl.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hp := sum_pos u
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hm := mass_pos u l
    have hu := (u i).property
    have ha : 1 ≤ D * ((u i).val + l i) := by
      rw [mul_add]
      exact le_add_of_le_of_nonneg ((inv_le_iff_one_le_mul₀ hu).mp
        (by linarith [size_inv u i,Nat.cast_nonneg (α := ℝ) (degree l)])) (by positivity)
    calc
      _ ≤ mass u l * D := by gcongr; linarith [size_ge u]
      _ ≤ mass u l * D * (D * ((u i).val + l i)) := le_mul_of_one_le_right (by positivity) ha
      _ = _ := by ring

theorem kernel_bound (u : Shape (n+1)) (d : ℕ) (hx : Simplex x) (hy : Simplex y) :
    kernel u d x y ≤ ((size u + d)^2)^d := by
  apply le_trans _ (draw_const x d 0 hx _).le
  apply draw_mono _ _ _ _ _ hx
  intro l hl
  have he : degree l = d := by simpa [degree] using hl
  rw [div_le_iff₀ (mass_pos u l),← he]
  exact (power_bound y l hy).2.trans (mass_lower u l le_rfl)


theorem factor_nonneg (u : Shape (n+1)) (d i : ℕ) : 0 ≤ factor (sum u) d i := by
  rcases lt_or_ge d i with h|h
  · rw [factor_vanish _ h]
  have ha := sum_pos u
  apply Finset.prod_nonneg
  intro j hj
  have hj' : (j:ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.mp hj).le.trans h
  exact div_nonneg (sub_nonneg.mpr hj') (by positivity)

theorem factor_le (u : Shape (n+1)) (d i : ℕ) : factor (sum u) d i ≤ 1 := by
  rcases lt_or_ge d i with h|h
  · rw [factor_vanish _ h]; norm_num
  have ha := sum_pos u
  apply Finset.prod_le_one₀
  · intro j hj
    have hj' : (j:ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.mp hj).le.trans h
    exact div_nonneg (sub_nonneg.mpr hj') (by positivity)
  · intro j _
    apply (div_le_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) j]

theorem factor_lower (u : Shape (n+1)) (d : ℕ) :
    1 ≤ ((size u + d)^2)^d * factor (sum u) d d := by
  have ha := sum_pos u
  unfold Spectral.factor
  have e : ((size u + d)^2)^d = ∏ _j ∈ Finset.range d, (size u + d)^2 := by simp
  rw [e,← Finset.prod_mul_distrib]
  apply Finset.one_le_prod₀
  intro j hj
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  have h : (j:ℝ)+1 ≤ d := by exact_mod_cast Finset.mem_range.mp hj
  apply le_trans _ (le_mul_of_one_le_right (sq_nonneg _) (by linarith : 1 ≤ (d:ℝ)-j))
  nlinarith [sq_nonneg (size u + d - 1),size_ge u]

end FlagAreas.SimplexJacobi
