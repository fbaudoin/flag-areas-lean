module

public import FlagAreas.Jacobi.Orthogonal

/-! Classical endpoint normalization and squared norm of the shifted Jacobi polynomial. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Jacobi

variable {a b z w : ℝ} {m k d : ℕ} {f g : ℝ → ℝ}

theorem rising_sum (a : ℝ) (m k : ℕ) :
    rising a (m+k) = rising a m * rising (a+m) k := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    rw [← Nat.add_assoc,rising_end,ih,rising_end (a+m)]
    push_cast
    ring

theorem rising_one (m : ℕ) : rising 1 m = m.factorial := by
  induction m with
  | zero => simp [rising]
  | succ m ih => rw [rising_end,ih,Nat.factorial_succ];push_cast;ring

theorem beta_rising (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    beta (a+m) b = beta a b * rising a m / rising (a+b) m := by
  induction m with
  | zero => simp [rising]
  | succ m ih =>
    push_cast
    rw [← add_assoc,beta_step (by positivity) hb,ih,rising_end,rising_end (a+b),
      div_mul_eq_div_div]
    ring

theorem beta_symm (a b : ℝ) : beta a b = beta b a := by
  unfold beta
  rw [mul_comm,add_comm]

def scale (a b : ℝ) (m : ℕ) :=
  beta a b * rising a m * rising b m / (rising (a+b) m * m.factorial)

theorem scale_pos (ha : 0 < a) (hb : 0 < b) (m : ℕ) : 0 < scale a b m :=
  div_pos (mul_pos (mul_pos (beta_pos ha hb) (rising_pos ha _)) (rising_pos hb _))
    (mul_pos (rising_pos (add_pos ha hb) _) (by positivity))

theorem scale_symm (a b : ℝ) (m : ℕ) : scale a b m = scale b a m := by
  unfold scale
  rw [beta_symm a b,add_comm a b]
  ring

theorem scale_eq (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    scale a b m = beta (a+m) b * rising b m / m.factorial := by
  rw [scale,beta_rising ha hb,div_mul_eq_div_div]
  ring

theorem scale_next (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    scale a b (m+1) = ((b+m)/(m+1)) * scale (a+1) b m := by
  rw [scale_eq ha hb,scale_eq (by positivity) hb,rising_end,Nat.factorial_succ]
  push_cast
  rw [show a+(m+1) = a+1+m by ring,div_mul_eq_div_div]
  ring

theorem scale_other (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    scale a b (m+1) = ((a+m)/(m+1)) * scale a (b+1) m := by
  rw [scale_symm,scale_next hb ha,scale_symm (b+1) a]

def shiftedJacobi (a b : ℝ) (m : ℕ) (z : ℝ) := scale a b m * jac a b m z

theorem shifted_zero (ha : 0 < a) (hb : 0 < b) (z : ℝ) : shiftedJacobi a b 0 z = 1 := by
  simp [shiftedJacobi,jac,homogeneous,scale,rising,(beta_pos ha hb).ne']

theorem shifted_step (ha : 0 < a) (hb : 0 < b) (m : ℕ) (z : ℝ) :
    shiftedJacobi a b (m+1) z = ((b+m)*z*shiftedJacobi (a+1) b m z -
      (a+m)*(1-z)*shiftedJacobi a (b+1) m z) / (m+1) := by
  unfold shiftedJacobi
  rw [jac_succ,mul_sub]
  nth_rw 1 [scale_next ha hb]
  rw [scale_other ha hb]
  ring

theorem shifted_one (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    shiftedJacobi a b m 1 = rising b m / m.factorial := by
  induction m generalizing a with
  | zero => simp [shifted_zero ha hb,rising]
  | succ m ih =>
    rw [shifted_step ha hb,ih (by positivity),rising_end,Nat.factorial_succ]
    push_cast
    rw [div_mul_eq_div_div]
    ring

theorem scaled_lead (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    scale a b m * lead a b m = rising (a+b+m-1) m / m.factorial := by
  induction m generalizing a b with
  | zero => simp [lead,scale,rising,(beta_pos ha hb).ne']
  | succ m ih =>
    rw [lead,mul_add]
    nth_rw 1 [scale_next ha hb]
    rw [scale_other ha hb,mul_assoc,ih (by positivity) hb,mul_assoc _ (scale _ _ _),
      ih ha (by positivity),rising_end,Nat.factorial_succ]
    push_cast
    rw [show a+1+b+m-1 = a+b+m by ring,show a+(b+1)+m-1 = a+b+m by ring,
      show a+b+(m+1)-1 = a+b+m by ring,div_mul_eq_div_div]
    ring

def normFactor (a b : ℝ) (m : ℕ) :=
  rising (a+b+m-1) m * rising a m * rising b m / m.factorial

theorem moment_formula (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    moment a b m m = m.factorial / rising (a+b+m) m := by
  simpa [rising_one,rising] using moment_high ha hb m 0

theorem scaled_norm (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    scale a b m ^ 2 * sqNorm a b m = beta a b * normFactor a b m / rising (a+b) (2*m) := by
  rw [sqNorm,moment_formula ha hb,
    show ∀ A B C : ℝ, A^2 * (B*C) = A*(A*B)*C by intros;ring,scaled_lead ha hb,
    scale,normFactor,two_mul,rising_sum]
  have h := rising_pos (add_pos ha hb) m
  have h' := rising_pos (show 0 < a+b+m by positivity) m
  field_simp

theorem shifted_orthogonal (ha : 0 < a) (hb : 0 < b) (m k : ℕ) :
    pair a b (fun z => shiftedJacobi a b m z * shiftedJacobi a b k z) =
      if m = k then beta a b * normFactor a b m / rising (a+b) (2*m) else 0 := by
  have he (z : ℝ) : shiftedJacobi a b m z * shiftedJacobi a b k z =
      (scale a b m * scale a b k) * (jac a b m z * jac a b k z) := by
    unfold shiftedJacobi;ring
  simp_rw [he,pair_scale]
  change _ * test a b m (jac a b k) = _
  rw [orthogonal ha hb]
  split
  · subst k;rw [← sq,scaled_norm ha hb]
  · rw [mul_zero]

end FlagAreas.Jacobi
