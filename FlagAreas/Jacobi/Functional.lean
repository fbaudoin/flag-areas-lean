module

public import FlagAreas.Jacobi.Rodrigues

/-! Triangular reduction for the shifted Jacobi family. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Jacobi

variable {a b z w : ℝ} {m k d : ℕ} {f g : ℝ → ℝ}

structure Functional (L : (ℝ → ℝ) → ℝ) : Prop where
  sub : ∀ {f g}, Continuous f → Continuous g → L (fun z => f z - g z) = L f - L g
  scale : ∀ (c : ℝ) {f}, Continuous f → L (fun z => c * f z) = c * L f

variable {L R : (ℝ → ℝ) → ℝ}

theorem Functional.diff (h : Functional L) (g : Functional R) :
    Functional (fun f => L f - R f) where
  sub hf hg := by rw [h.sub hf hg,g.sub hf hg];ring
  scale c _ hf := by rw [h.scale c hf,g.scale c hf];ring

theorem Functional.mult (h : Functional L) (c : ℝ) :
    Functional (fun f => c * L f) where
  sub hf hg := by rw [h.sub hf hg];ring
  scale d _ hf := by rw [h.scale d hf];ring

theorem Functional.sum {ι : Type*} (s : Finset ι) (G : ι → (ℝ → ℝ) → ℝ)
    (h : ∀ i, Functional (G i)) : Functional (fun f => ∑ i ∈ s, G i f) where
  sub hf hg := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (h i).sub hf hg
  scale c _ hf := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (h i).scale c hf

theorem Functional.multiply (h : Functional L) (hf : Continuous f) :
    Functional (fun g => L (fun z => f z * g z)) where
  sub hg hk := by simp_rw [mul_sub];exact h.sub (hf.mul hg) (hf.mul hk)
  scale c _ hg := by simp_rw [mul_left_comm _ c];exact h.scale c (hf.mul hg)

theorem at_point (z : ℝ) : Functional (fun f => f z) := ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem pair_linear (ha : 0 < a) (hb : 0 < b) : Functional (pair a b) :=
  ⟨pair_sub ha hb,fun c _ _ => pair_scale a b c _⟩

def lead (a b : ℝ) : ℕ → ℝ
  | 0 => (beta a b)⁻¹
  | m+1 => lead (a+1) b m + lead a (b+1) m

theorem lead_pos (ha : 0 < a) (hb : 0 < b) (m : ℕ) : 0 < lead a b m := by
  induction m generalizing a b with
  | zero => exact inv_pos.mpr (beta_pos ha hb)
  | succ m ih => exact add_pos (ih (by positivity) hb) (ih ha (by positivity))

theorem reduction (h : Functional L) (a b : ℝ) (m : ℕ)
    (h0 : ∀ k : ℕ, k < m → L (fun z => z^k) = 0) :
    L (jac a b m) = lead a b m * L (fun z => z^m) := by
  induction m generalizing a b L with
  | zero =>
    change L (fun _ => (beta a b)⁻¹) = _
    simpa [lead] using h.scale (beta a b)⁻¹ (continuous_const (y := (1:ℝ)))
  | succ m ih =>
    have H := h.multiply (show Continuous (fun z : ℝ => z) from continuous_id)
    have h1 (k : ℕ) (hk : k < m) : L (fun z => z * z^k) = 0 := by
      simp_rw [← pow_succ']
      exact h0 _ (by omega)
    have h2 := ih h a (b+1) (fun k hk => h0 k (by omega))
    rw [h0 _ (by omega),mul_zero] at h2
    have he : jac a b (m+1) = fun z =>
        z * jac (a+1) b m z - (jac a (b+1) m z - z * jac a (b+1) m z) := by
      funext z;rw [jac_succ];ring
    rw [he,h.sub (by fun_prop) (by fun_prop),h.sub (jac_cont _ _ _) (by fun_prop),
      h2,ih H (a+1) b h1,ih H a (b+1) h1,lead]
    simp_rw [pow_succ']
    ring

theorem determine (h : Functional L) (ha : 0 < a) (hb : 0 < b)
    (h0 : ∀ j, j ≤ d → L (jac a b j) = 0) (hk : k ≤ d) :
    L (fun z => z^k) = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have H := h0 k hk
    rw [reduction h a b k (fun j hj => ih j hj (hj.le.trans hk))] at H
    exact (mul_eq_zero.mp H).resolve_left (lead_pos ha hb k).ne'

theorem mixed_zero (h : Functional L) (h0 : ∀ j : ℕ, j ≤ d → L (fun z => z^j) = 0)
    (hk : k+m ≤ d) : L (fun z => z^k * (1-z)^m) = 0 := by
  induction m generalizing k with
  | zero => simpa using h0 k (by omega)
  | succ m ih =>
    have he : (fun z : ℝ => z^k * (1-z)^(m+1)) =
        fun z => z^k * (1-z)^m - z^(k+1) * (1-z)^m := by
      funext z;ring
    rw [he,h.sub (by fun_prop) (by fun_prop),ih (by omega),ih (by omega),sub_self]

end FlagAreas.Jacobi
