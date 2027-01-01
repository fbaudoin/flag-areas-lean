module

public import FlagAreas.Simplex.Evolution

/-! Scalar comparison for the pure-death equations. -/

open Filter Topology MeasureTheory Set Real
open FlagAreas.Endpoint

@[expose] public noncomputable section

namespace FlagAreas.Dirichlet

variable {n : ℕ}

theorem monotone_right {f g : ℝ → ℝ} {a : ℝ}
    (h : ∀ s ∈ Ici a, HasDerivWithinAt f (g s) (Ici a) s)
    (hg : ∀ s ∈ Ici a, 0 ≤ g s) : MonotoneOn f (Ici a) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun s hs =>
    (h s hs).continuousWithinAt) (fun s hs => (h s (interior_subset hs)).differentiableWithinAt.mono
      interior_subset) ?_
  intro s hs
  rw [((h s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
  exact hg s (interior_subset hs)

theorem scalar_compare {f g f' g' : ℝ → ℝ} {a : ℝ} (c : ℝ)
    (hf : ∀ s ∈ Ici a, HasDerivWithinAt f (f' s) (Ici a) s)
    (hg : ∀ s ∈ Ici a, HasDerivWithinAt g (g' s) (Ici a) s)
    (h0 : f a ≤ g a)
    (hd : ∀ s ∈ Ici a, f' s + c * f s ≤ g' s + c * g s)
    {t : ℝ} (ht : a ≤ t) : f t ≤ g t := by
  let F (s : ℝ) := (g s - f s) * Real.exp (c*s)
  let G (s : ℝ) := ((g' s + c*g s) - (f' s + c*f s)) * Real.exp (c*s)
  have D (s : ℝ) (hs : s ∈ Ici a) : HasDerivWithinAt F (G s) (Ici a) s := by
    convert ((hg s hs).sub (hf s hs)).mul
      (((hasDerivAt_id' s).const_mul c).exp.hasDerivWithinAt) using 1
    unfold G
    simp only [Pi.sub_apply]
    ring
  have E := monotone_right D (fun s hs =>
    mul_nonneg (sub_nonneg.mpr (hd s hs)) (Real.exp_pos _).le) (mem_Ici.mpr le_rfl) ht ht
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    ((mul_nonneg (sub_nonneg.mpr h0) (Real.exp_pos _).le).trans E) (Real.exp_pos _))

def Cascade (L : ℕ → ℝ) (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ d t, 0 ≤ t → HasDerivWithinAt (F (d+1))
    (L (d+1) * (F d t - F (d+1) t)) (Ici 0) t

def slope (L : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (d : ℕ) (s : ℝ) :=
  L d * (F (d-1) s - F d s)

variable {L : ℕ → ℝ} {F : ℕ → ℝ → ℝ}

theorem Cascade.deriv (h : Cascade L F) (h0 : ∀ s, 0 ≤ s → F 0 s = 1)
    (d : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    HasDerivWithinAt (F d) (slope L F d s) (Ici 0) s := by
  cases d with
  | zero =>
    simp only [slope,Nat.zero_sub,sub_self,mul_zero]
    exact (hasDerivAt_const s (1:ℝ)).hasDerivWithinAt.congr (fun t ht => h0 t ht) (h0 s hs)
  | succ d => exact h d s hs

theorem Cascade.slope_cascade (h : Cascade L F) (h0 : ∀ s, 0 ≤ s → F 0 s = 1) :
    Cascade L (slope L F) := by
  intro d t ht
  exact ((h.deriv h0 d t ht).sub (h.deriv h0 (d+1) t ht)).const_mul _

theorem Cascade.neg (h : Cascade L F) : Cascade L (fun d s => - F d s) := by
  intro d t ht
  convert (h d t ht).neg using 1
  ring

theorem loss_bound (u : Coord n) (hn : 0 < n) (d : ℕ) :
    2 * (d:ℝ)^2 ≤ loss u d := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh : 0 ≤ ∑ j, |u j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [loss,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)


/-- The factor compensating for all degrees above a fixed source i. -/
def term (B : ℕ → ℝ) (i d : ℕ) (s : ℝ) :=
  B i * Real.exp ((i:ℝ)^2 * (2/((i:ℝ)+1) - 2/((d:ℝ)+1) - s))

def envelope (B : ℕ → ℝ) (d : ℕ) (s : ℝ) :=
  ∑ i ∈ Finset.range (d+1), term B i d s

def envelopeD (B : ℕ → ℝ) (d : ℕ) (s : ℝ) :=
  ∑ i ∈ Finset.range (d+1), -((i:ℝ)^2) * term B i d s

variable (B : ℕ → ℝ)

theorem envelope_deriv (d : ℕ) (s : ℝ) :
    HasDerivAt (envelope B d) (envelopeD B d s) s := by
  unfold envelope envelopeD
  apply HasDerivAt.fun_sum
  intro i _
  convert (((((hasDerivAt_id' s).const_sub (2/((i:ℝ)+1) - 2/((d:ℝ)+1))).const_mul
    ((i:ℝ)^2)).exp).const_mul (B i)) using 1
  · rfl
  unfold term
  ring

theorem exp_compare {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hb : 2*a ≤ c)
    (h : 2*a ≤ c*b) : c ≤ (c-a) * Real.exp b := by
  have hn : 0 ≤ c-a := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp b) hn)
  have he := mul_le_mul_of_nonneg_left h hn
  apply le_of_mul_le_mul_left _ hc
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hb)]

theorem rate_compare (d i : ℕ) (hi : i ≤ d+1) (c : ℝ)
    (hc : 2 * (↑(d+1):ℝ)^2 ≤ c) :
    c ≤ (c-(i:ℝ)^2) * Real.exp ((i:ℝ)^2 * (2/((d:ℝ)+1) - 2/((d:ℝ)+1+1))) := by
  push_cast at hc
  have h : (i:ℝ) ≤ d+1 := by exact_mod_cast hi
  apply exp_compare (sq_nonneg _) (by linarith [show 0 < ((d:ℝ)+1)^2 by positivity])
    (le_trans (by gcongr) hc)
  rw [← mul_assoc, mul_comm c, mul_assoc]
  rw [mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  field_simp
  nlinarith [show (0:ℝ) ≤ d by positivity]


theorem envelope_ineq (hB : ∀ i, 0 ≤ B i) (d : ℕ) (s c : ℝ)
    (hc : 2 * (↑(d+1):ℝ)^2 ≤ c) :
    c * envelope B d s ≤ envelopeD B (d+1) s + c * envelope B (d+1) s := by
  simp only [envelopeD,envelope,Finset.mul_sum,← Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (n := d+1)]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum ?_) ?_
  · intro i hi
    have H := rate_compare d i (Finset.mem_range.mp hi).le c hc
    rw [← add_mul,neg_add_eq_sub]
    unfold term
    push_cast
    have he : (i:ℝ)^2 * (2/((i:ℝ)+1) - 2/((d:ℝ)+1+1) - s) =
        (i:ℝ)^2 * (2/((d:ℝ)+1) - 2/((d:ℝ)+1+1)) +
        (i:ℝ)^2 * (2/((i:ℝ)+1) - 2/((d:ℝ)+1) - s) := by ring
    rw [he, Real.exp_add]
    exact (mul_le_mul_of_nonneg_right H (mul_nonneg (hB i) (Real.exp_pos _).le)).trans_eq
      (by ring)
  · rw [← add_mul,neg_add_eq_sub]
    exact mul_nonneg (by linarith [sq_nonneg (↑(d+1):ℝ)])
      (mul_nonneg (hB _) (Real.exp_pos _).le)

theorem Cascade.upper (h : Cascade L F) (hL : ∀ d : ℕ, 2 * (d:ℝ)^2 ≤ L d)
    (hB : ∀ i, 0 ≤ B i) (h₀ : ∀ t, 0 ≤ t → F 0 t = 0)
    (hi : ∀ i, F i 0 ≤ B i) (d : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    F d t ≤ envelope B d t := by
  induction d generalizing t with
  | zero =>
    rw [h₀ t ht]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hB i) (Real.exp_pos _).le
  | succ d ih =>
    apply scalar_compare (L (d+1)) (h d)
      (fun s _ => (envelope_deriv B (d+1) s).hasDerivWithinAt) _ _ ht
    · apply (hi _).trans
      rw [envelope,Finset.sum_range_succ]
      have he : term B (d+1) (d+1) 0 = B (d+1) := by simp [term]
      rw [he]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hB i) (Real.exp_pos _).le)
    · intro s hs
      rw [mul_sub,sub_add_cancel]
      exact (mul_le_mul_of_nonneg_left (ih s hs)
        (le_trans (by positivity) (hL _))).trans (envelope_ineq B hB d s _ (hL _))

end FlagAreas.Dirichlet
