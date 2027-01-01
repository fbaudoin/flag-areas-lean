module

public import FlagAreas.Endpoint.Modes
public import Mathlib.Analysis.SpecialFunctions.Bernstein

/-! A positive approximation argument on the closed simplex. -/

open Filter Topology Set
open scoped unitInterval

@[expose] public noncomputable section

namespace FlagAreas.Endpoint

variable {n : ℕ}

def Simplex (x : Coord n) : Prop := (∀ j, x j ∈ Icc (0 : ℝ) 1) ∧ ∑ j, x j = 1

/-- Positive linear combinations of monomials, closed under bounded pointwise
limits on the simplex. Only the values on the simplex matter. -/
inductive Cone : (Coord n → ℝ) → Prop
  | monomial (k : Index n) : Cone (power k)
  | add {f g} : Cone f → Cone g → Cone (fun x => f x + g x)
  | scale {f} (c : ℝ) (hc : 0 ≤ c) : Cone f → Cone (fun x => c * f x)
  | lim {f} (F : ℕ → Coord n → ℝ) (C : ℝ) (h : ∀ i, Cone (F i))
      (hb : ∀ i x, Simplex x → ‖F i x‖ ≤ C)
      (hl : ∀ x, Simplex x → Tendsto (fun i => F i x) atTop (𝓝 (f x))) : Cone f

variable {f g : Coord n → ℝ}

theorem Cone.bound (h : Cone f) : ∃ C : ℝ, ∀ x, Simplex x → ‖f x‖ ≤ C := by
  induction h with
  | monomial k =>
    refine ⟨1, fun x hx => ?_⟩
    rw [power,norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
      rw [norm_pow,Real.norm_of_nonneg (hx.1 j).1]
      exact pow_le_one₀ (hx.1 j).1 (hx.1 j).2
  | add _ _ h₁ h₂ =>
    obtain ⟨a,ha⟩ := h₁
    obtain ⟨b,hb⟩ := h₂
    exact ⟨a+b, fun x hx => (norm_add_le _ _).trans (add_le_add (ha x hx) (hb x hx))⟩
  | scale c _ _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨‖c‖*a, fun x hx => by rw [norm_mul]; gcongr; exact ha x hx⟩
  | lim F C _ hb hl _ =>
    exact ⟨C, fun x hx => le_of_tendsto (hl x hx).norm (.of_forall fun i => hb i x hx)⟩

theorem Cone.congr (h : Cone f) (he : ∀ x, Simplex x → f x = g x) : Cone g := by
  obtain ⟨C,hC⟩ := h.bound
  exact .lim (fun _ => f) C (fun _ => h) (fun _ => hC)
    fun x hx => by rw [← he x hx]; exact tendsto_const_nhds

theorem Cone.one : Cone (n := n) (fun _ => 1) := by
  simpa [power,show (power (0 : Index n)) = fun _ => 1 by funext; simp [power]]
    using (Cone.monomial (0 : Index n))

theorem Cone.const {c : ℝ} (hc : 0 ≤ c) : Cone (n := n) (fun _ => c) := by
  simpa using (Cone.one (n := n)).scale c hc

theorem Cone.sum {ι : Type*} (s : Finset ι) {F : ι → Coord n → ℝ}
    (h : ∀ i, Cone (F i)) : Cone (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Cone.const (n := n) (le_refl (0:ℝ)))
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem Cone.mul_power (hf : Cone f) (k : Index n) :
    Cone (fun x => f x * power k x) := by
  induction hf with
  | monomial l =>
    exact (Cone.monomial (l+k)).congr fun x _ => by
      simp [power,pow_add,Finset.prod_mul_distrib]
  | add _ _ h₁ h₂ => simp only [add_mul]; exact h₁.add h₂
  | scale c hc _ ih => simp only [mul_assoc]; exact ih.scale c hc
  | lim F C _ hb hl ih =>
    obtain ⟨a,ha⟩ := (Cone.monomial k).bound
    refine .lim _ (max C 0 * a) ih (fun i x hx => ?_) fun x hx => (hl x hx).mul_const _
    rw [norm_mul]
    exact mul_le_mul ((hb i x hx).trans (le_max_left _ _)) (ha x hx) (norm_nonneg _) (by simp)

theorem Cone.mul (hf : Cone f) (hg : Cone g) : Cone (fun x => f x * g x) := by
  induction hg with
  | monomial l => exact hf.mul_power l
  | add _ _ h₁ h₂ => simp only [mul_add]; exact h₁.add h₂
  | scale c hc _ ih => exact (ih.scale c hc).congr fun _ _ => by ring
  | lim F C _ hb hl ih =>
    obtain ⟨a,ha⟩ := hf.bound
    refine .lim _ (max a 0 * C) ih (fun i x hx => ?_) fun x hx => (hl x hx).const_mul _
    rw [norm_mul]
    exact mul_le_mul ((ha x hx).trans (le_max_left _ _)) (hb i x hx) (norm_nonneg _) (by simp)

theorem Cone.pow (hf : Cone f) (d : ℕ) : Cone (fun x => f x ^ d) := by
  induction d with
  | zero => simp only [pow_zero]; exact Cone.one
  | succ d ih => simp only [pow_succ]; exact ih.mul hf


theorem Cone.coord (j : Fin n) : Cone (fun x : Coord n => x j) := by
  apply (Cone.monomial (fun i => if i = j then 1 else 0)).congr
  intro x _
  simp [power]

theorem Cone.other (j : Fin n) : Cone (fun x : Coord n => 1 - x j) := by
  apply (Cone.sum (Finset.univ.erase j) (fun i => Cone.coord i)).congr
  intro x hx
  rw [← hx.2,Finset.sum_erase_eq_sub (Finset.mem_univ _)]

def clip (a : ℝ) : I := ⟨max 0 (min a 1), by constructor <;> simp⟩

theorem clip_eq {a : ℝ} (h : a ∈ Icc (0:ℝ) 1) : (clip a : ℝ) = a := by
  simp [clip,min_eq_left h.2,max_eq_right h.1]

theorem Cone.continuous_coord (j : Fin n) (φ : C(I,ℝ)) (hφ : ∀ a, φ a ∈ I) :
    Cone (fun x : Coord n => φ (clip (x j))) := by
  let F (d : ℕ) (x : Coord n) := bernsteinApproximation d φ (clip (x j))
  refine Cone.lim F 1 ?_ ?_ ?_
  · intro d
    unfold F
    simp only [bernsteinApproximation.apply, smul_eq_mul]
    apply Cone.sum
    intro k
    apply ((((Cone.coord j).pow k.val).mul ((Cone.other j).pow (d-k.val))).scale
      (d.choose k.val * φ (bernstein.z k)) (mul_nonneg (by positivity) (hφ _).1)).congr
    intro x hx
    rw [bernstein_apply,clip_eq (hx.1 j)]
    ring
  · intro d x _
    unfold F
    rw [bernsteinApproximation.apply]
    refine (norm_sum_le _ _).trans ?_
    conv_rhs => rw [← bernstein.probability d (clip (x j))]
    apply Finset.sum_le_sum
    intro k _
    rw [smul_eq_mul,Real.norm_of_nonneg (mul_nonneg bernstein_nonneg (hφ _).1)]
    exact mul_le_of_le_one_right bernstein_nonneg (hφ _).2
  · intro x _
    exact (continuous_eval_const (clip (x j))).continuousAt.tendsto.comp
      (bernsteinApproximation_uniform φ)

end FlagAreas.Endpoint
