module

public import FlagAreas.Area.Probability

/-! A fourth moment argument for random signs, with a finite recursive average. -/

open Filter Topology MeasureTheory Set

@[expose] public noncomputable section

namespace FlagAreas.Stratonovich

abbrev Signs := ℕ → Bool

def avg : ℕ → (Signs → ℝ) → ℝ
  | 0,F => F (fun _ => false)
  | n+1,F => avg n (fun σ => (F (Function.update σ n true) + F (Function.update σ n false))/2)

def signed (a : ℕ → ℝ) (n : ℕ) (σ : Signs) :=
  ∑ i ∈ Finset.range n, if σ i then a i else -a i

def energy (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, (a i)^2

variable (n : ℕ) (F G : Signs → ℝ) (a : ℕ → ℝ)

theorem avg_mono (h : ∀ σ, F σ ≤ G σ) : avg n F ≤ avg n G := by
  induction n generalizing F G with
  | zero => exact h _
  | succ n ih =>
    rw [avg,avg]
    exact ih _ _ fun σ => div_le_div_of_nonneg_right (add_le_add (h _) (h _)) (by norm_num)

@[simp] theorem avg_const (c : ℝ) : avg n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [avg,show (c+c)/2 = c by ring,ih]

theorem avg_add : avg n (fun σ => F σ + G σ) = avg n F + avg n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    rw [avg,avg,avg,← ih]
    congr 1; funext σ; ring

theorem avg_mul (d : ℝ) : avg n (fun σ => d * F σ) = d * avg n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [avg,avg,← ih]
    congr 1; funext σ; ring

theorem avg_le : ∃ σ, avg n F ≤ F σ := by
  induction n generalizing F with
  | zero => exact ⟨_,le_rfl⟩
  | succ n ih =>
    rw [avg]
    obtain ⟨σ,h⟩ := ih (fun σ => (F (Function.update σ n true) + F (Function.update σ n false))/2)
    rcases le_total (F (Function.update σ n true)) (F (Function.update σ n false)) with he|he
    · exact ⟨Function.update σ n false,h.trans (by linarith)⟩
    exact ⟨Function.update σ n true,h.trans (by linarith)⟩

theorem signed_update (σ : Signs) (b : Bool) :
    signed a (n+1) (Function.update σ n b) = signed a n σ + if b then a n else -a n := by
  simp only [signed,Finset.sum_range_succ,Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_range.mp hi).ne]

theorem second : avg n (fun σ => (signed a n σ)^2) = energy a n := by
  induction n with
  | zero => simp [avg,signed,energy]
  | succ n ih =>
    have E (σ : Signs) :
        ((signed a (n+1) (Function.update σ n true))^2 +
         (signed a (n+1) (Function.update σ n false))^2)/2 =
          (signed a n σ)^2 + (a n)^2 := by simp [signed_update]; ring
    simp only [avg,E,avg_add,ih,avg_const,energy,Finset.sum_range_succ]

theorem fourth : avg n (fun σ => (signed a n σ)^4) ≤ 3 * (energy a n)^2 := by
  induction n with
  | zero => simp [avg,signed,energy]
  | succ n ih =>
    have E (σ : Signs) :
        ((signed a (n+1) (Function.update σ n true))^4 +
         (signed a (n+1) (Function.update σ n false))^4)/2 =
          (signed a n σ)^4 + (6*(a n)^2)*(signed a n σ)^2 + (a n)^4 := by
      simp [signed_update]; ring
    rw [avg]
    simp only [E,avg_add,avg_const,avg_mul,second]
    rw [show energy a (n+1) = energy a n + (a n)^2 by simp [energy,Finset.sum_range_succ]]
    nlinarith [sq_nonneg ((a n)^2)]


def large (d y : ℝ) : ℝ := if d ≤ |y| then 1 else 0

theorem tail (d : ℝ) (hd : 0 < d) (he : 4*d^2 ≤ energy a n) :
    1 ≤ 9 * avg n (fun σ => large d (signed a n σ)) := by
  let S := energy a n
  have hs : 0 < S := lt_of_lt_of_le (by positivity) he
  have H (σ : Signs) :
      6*S*(signed a n σ)^2 + (-1)*(signed a n σ)^4 ≤
      2*S^2 + 9*S^2*large d (signed a n σ) := by
    unfold large
    split_ifs with h
    · nlinarith [sq_nonneg ((signed a n σ)^2-3*S)]
    have hb : (signed a n σ)^2 < d^2 := by
      rw [← sq_abs]
      exact pow_lt_pow_left₀ (lt_of_not_ge h) (abs_nonneg _) (by decide)
    have h' : 4*(signed a n σ)^2 ≤ S := le_trans (by linarith : 4*(signed a n σ)^2 ≤ 4*d^2) he
    nlinarith [mul_le_mul_of_nonneg_left h' hs.le,sq_nonneg ((signed a n σ)^2)]
  have K := avg_mono n _ _ H
  simp only [avg_add,avg_mul,avg_const,second] at K
  apply le_of_mul_le_mul_left _ (show 0 < S^2 by positivity)
  have h4 : avg n (fun σ => (signed a n σ)^4) ≤ 3*S^2 := fourth n a
  change 6*S*S + _ ≤ _ at K
  nlinarith

end FlagAreas.Stratonovich
