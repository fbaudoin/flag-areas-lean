module

public import FlagAreas.Jacobi.Functional

/-! Orthogonality and finite reconstruction for beta weights. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Jacobi

variable {a b z w : ℝ} {m k d : ℕ} {f g : ℝ → ℝ}

def sqNorm (a b : ℝ) (m : ℕ) := lead a b m * moment a b m m

theorem sqNorm_pos (ha : 0 < a) (hb : 0 < b) (m : ℕ) : 0 < sqNorm a b m :=
  mul_pos (lead_pos ha hb m) (moment_diag ha hb m)

def test (a b : ℝ) (m : ℕ) (f : ℝ → ℝ) :=
  pair a b (fun z => jac a b m z * f z)

theorem test_linear (ha : 0 < a) (hb : 0 < b) (m : ℕ) : Functional (test a b m) :=
  (pair_linear ha hb).multiply (jac_cont a b m)

theorem test_low (ha : 0 < a) (hb : 0 < b) (h : k < m) :
    test a b m (jac a b k) = 0 := by
  rw [reduction (test_linear ha hb m) a b k
    (fun j hj => moment_low ha hb (hj.trans h)),show test a b m (fun z => z^k) = 0 from
      moment_low ha hb h,mul_zero]

theorem orthogonal (ha : 0 < a) (hb : 0 < b) (m k : ℕ) :
    test a b m (jac a b k) = if m = k then sqNorm a b m else 0 := by
  rcases lt_trichotomy k m with h|rfl|h
  · rw [test_low ha hb h,ite_eq_right h.ne']
  · rw [ite_eq_left rfl,reduction (test_linear ha hb k) a b k
      (fun j hj => moment_low ha hb hj)]
    rfl
  · rw [ite_eq_right h.ne]
    have he : test a b m (jac a b k) = test a b k (jac a b m) := by
      unfold test
      simp_rw [mul_comm (jac a b m _)]
    rw [he,test_low ha hb h]

def evaluate (a b : ℝ) (d : ℕ) (z : ℝ) (f : ℝ → ℝ) :=
  ∑ m ∈ Finset.range (d+1), (jac a b m z / sqNorm a b m) * test a b m f

theorem evaluate_linear (ha : 0 < a) (hb : 0 < b) (d : ℕ) (z : ℝ) :
    Functional (evaluate a b d z) :=
  Functional.sum _ _ fun m => (test_linear ha hb m).mult _

theorem evaluate_jac (ha : 0 < a) (hb : 0 < b) (hk : k ≤ d) (z : ℝ) :
    evaluate a b d z (jac a b k) = jac a b k z := by
  unfold evaluate
  simp_rw [orthogonal ha hb]
  simp [mul_ite,Finset.mem_range,Nat.lt_succ_of_le hk,div_mul_cancel₀ _ (sqNorm_pos ha hb k).ne']

theorem recover_mixed (ha : 0 < a) (hb : 0 < b) (hk : k+m ≤ d) (z : ℝ) :
    evaluate a b d z (fun w => w^k * (1-w)^m) = z^k * (1-z)^m := by
  have H := (evaluate_linear ha hb d z).diff (at_point z)
  exact sub_eq_zero.mp (mixed_zero H (d := d) (fun _ hj =>
    determine H ha hb (fun _ h => sub_eq_zero.mpr (evaluate_jac ha hb h z)) hj) hk)

theorem vanish_mixed (ha : 0 < a) (hb : 0 < b) (hk : k+m < d) :
    test a b d (fun w => w^k * (1-w)^m) = 0 :=
  mixed_zero (test_linear ha hb d) (d := k+m) (fun _ hj => moment_low ha hb (hj.trans_lt hk)) le_rfl

end FlagAreas.Jacobi
