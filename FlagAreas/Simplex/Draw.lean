module

public import FlagAreas.Simplex.Raise

/-! Multinomial averaging via successive draws. -/

open Filter Topology MeasureTheory Set Real
open FlagAreas.Endpoint

@[expose] public noncomputable section

namespace FlagAreas.Dirichlet

variable {n : ℕ}

def draw (x : Coord n) : ℕ → Index n → (Index n → ℝ) → ℝ
  | 0, k, f => f k
  | d+1, k, f => ∑ i, x i * draw x d (raiseIdx k i) f

variable (x : Coord n) (d : ℕ) (k : Index n) (f g : Index n → ℝ)

theorem draw_congr (h : ∀ l, degree l = degree k + d → f l = g l) :
    draw x d k f = draw x d k g := by
  induction d generalizing k with
  | zero => exact h k (by simp)
  | succ d ih =>
    rw [draw,draw]
    refine Finset.sum_congr rfl fun i _ => congrArg (x i * ·) (ih _ ?_)
    intro l hl
    rw [degree_raise] at hl
    exact h l (by omega)

theorem draw_mono (hx : Simplex x) (h : ∀ l, degree l = degree k + d → f l ≤ g l) :
    draw x d k f ≤ draw x d k g := by
  induction d generalizing k with
  | zero => exact h k (by simp)
  | succ d ih =>
    rw [draw,draw]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _ ?_) (hx.1 i).1
    intro l hl
    rw [degree_raise] at hl
    exact h l (by omega)

theorem draw_const (hx : Simplex x) (c : ℝ) : draw x d k (fun _ => c) = c := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp only [draw,ih,← Finset.sum_mul,hx.2,one_mul]

theorem draw_add :
    draw x d k (fun l => f l + g l) = draw x d k f + draw x d k g := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp only [draw,ih,mul_add,Finset.sum_add_distrib]

theorem draw_scale (c : ℝ) :
    draw x d k (fun l => c * f l) = c * draw x d k f := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    rw [draw,draw,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ih]; ring

theorem draw_zero : draw x d k (fun _ => 0) = 0 := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp [draw,ih]

theorem draw_sum {ι : Type*} (s : Finset ι) (F : ι → Index n → ℝ) :
    draw x d k (fun l => ∑ i ∈ s, F i l) = ∑ i ∈ s, draw x d k (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [draw_zero]
  | insert i s hi ih => simp only [Finset.sum_insert hi,draw_add,ih]

theorem raise_comm (i j : Fin n) : raiseIdx (raiseIdx k i) j = raiseIdx (raiseIdx k j) i := by
  ext l
  simp only [raiseIdx]
  omega

theorem draw_shift (i : Fin n) :
    draw x d k (fun l => f (raiseIdx l i)) = draw x d (raiseIdx k i) f := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    rw [draw,draw]
    exact Finset.sum_congr rfl fun j _ => by rw [ih,raise_comm k j i]


theorem draw_first (i : Fin n) :
    (∑ j, x j * (↑(raiseIdx k j i) * f (raiseIdx k j))) =
      ↑(k i) * (∑ j, x j * f (raiseIdx k j)) + x i * f (raiseIdx k i) := by
  rw [Finset.mul_sum]
  have he (j : Fin n) : x j * (↑(raiseIdx k j i) * f (raiseIdx k j)) =
      ↑(k i) * (x j * f (raiseIdx k j)) + if i = j then x i * f (raiseIdx k i) else 0 := by
    by_cases h : i = j
    · subst j
      simp [raiseIdx]
      ring
    · simp [raiseIdx,h]
      ring
  simp_rw [he]
  simp [Finset.sum_add_distrib]

theorem draw_count (i : Fin n) :
    draw x (d+1) k (fun l => l i * f l) =
      k i * draw x (d+1) k f + ((d:ℝ)+1) * x i * draw x d (raiseIdx k i) f := by
  induction d generalizing k with
  | zero =>
    simp only [draw,Nat.cast_zero,zero_add,one_mul]
    exact draw_first x k f i
  | succ d ih =>
    rw [draw]
    conv_rhs => lhs; rhs; rw [draw]
    simp_rw [ih,mul_add]
    rw [Finset.sum_add_distrib,draw_first x k (fun l => draw x (d+1) l f) i]
    have he : (∑ j, x j * (((d:ℝ)+1) * x i * draw x d (raiseIdx (raiseIdx k j) i) f)) =
        ((d:ℝ)+1) * x i * draw x (d+1) (raiseIdx k i) f := by
      rw [draw,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [raise_comm k j i]; ring
    rw [he]
    push_cast
    ring

theorem draw_lower (i : Fin n) :
    draw x (d+1) 0 (fun l => l i * f (lower l i)) =
      ((d:ℝ)+1) * x i * draw x d 0 f := by
  rw [draw_count x d 0 (fun l => f (lower l i)) i]
  simp only [Pi.zero_apply,Nat.cast_zero,zero_mul,zero_add]
  rw [← draw_shift]
  have he (l : Index n) : lower (raiseIdx l i) i = l := by
    ext j
    by_cases h : j = i
    · subst j; simp [lower,raiseIdx]
    · simp [lower,raiseIdx,h]
  simp only [he]

end FlagAreas.Dirichlet
