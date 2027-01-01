module

public import FlagAreas.Construction.Path
public import Mathlib.Algebra.Order.BigOperators.Expect

/-! Uniform finite walks. Words store the most recent innovation first. -/

open MeasureTheory
open scoped ENNReal BigOperators

@[expose] public noncomputable section

namespace FlagAreas.Construction

variable {W X : Type*} [Fintype W] [Nonempty W] [MeasurableSpace X]

def empirical (x : W → X) : ProbabilityMeasure X :=
  ⟨(Fintype.card W : ℝ≥0∞)⁻¹ • ∑ w, Measure.dirac (x w), by
    constructor
    rw [smul_apply, sum_apply]
    simp [ENNReal.inv_mul_cancel, Fintype.card_ne_zero]⟩

theorem empirical_integral [MeasurableSingletonClass X] (x : W → X) (f : X → ℝ) :
    (∫ y, f y ∂(empirical x : Measure X)) = 𝔼 w, f (x w) := by
  unfold empirical
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  simp only [ProbabilityMeasure.coe_mk, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  rw [integral_finsetSum_measure (μ := fun w => Measure.dirac (x w)) (f := f) (fun _ _ => integrable_dirac (by simp))]
  simp

namespace Walk

variable {S D : Type*} (start : S) (jump : S → D → S)

def run : (k : ℕ) → (Fin k → D) → ℕ → S
  | 0, _ => fun _ => start
  | k+1, w => fun i =>
    if i ≤ k then run k (Fin.tail w) i else jump (run k (Fin.tail w) k) (w 0)

variable [Fintype D] [Nonempty D]

def E (k : ℕ) (f : (ℕ → S) → ℝ) : ℝ := 𝔼 w, f (run start jump k w)

omit [Nonempty D] in
theorem succ (k : ℕ) (f : (ℕ → S) → ℝ) :
    E start jump (k+1) f =
      E start jump k (fun x => 𝔼 d, f (fun i => if i ≤ k then x i else jump (x k) d)) := by
  unfold E
  let e : ((Fin k → D) × D) ≃ (Fin (k+1) → D) :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => D))
  rw [← Finset.expect_product', Finset.univ_product_univ]
  symm
  apply Fintype.expect_equiv e
  rintro ⟨w,d⟩
  simp [e, run, Fin.consEquiv]

def Past {A : Type*} (k : ℕ) (f : (ℕ → S) → A) : Prop :=
  ∀ x y, (∀ i, i ≤ k → x i = y i) → f x = f y

theorem restrict {k m : ℕ} (hm : k ≤ m) {f : (ℕ → S) → ℝ} (hf : Past k f) :
    E start jump m f = E start jump k f := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [succ, ← ih]
    congr 1
    funext x
    exact (Finset.expect_congr rfl fun d _ => hf _ x
      (fun i hi => ite_eq_left (hi.trans hm))).trans (Fintype.expect_const _)

/-- Conditioning the next step on the entire history up to time k. -/
theorem step {k m : ℕ} (hm : k < m) (f : (ℕ → S) → S → ℝ) (hf : Past k f) :
    E start jump m (fun x => f x (x (k+1))) =
      E start jump m (fun x => 𝔼 d, f x (jump (x k) d)) := by
  rw [restrict start jump (Nat.succ_le_of_lt hm) (f := fun x => f x (x (k+1)))
      (by intro x y h; dsimp only; rw [hf x y (fun i hi => h i (by omega)), h _ le_rfl]),
    restrict start jump (k := k) hm.le (f := fun x => 𝔼 d, f x (jump (x k) d))
      (by intro x y h; dsimp only; rw [hf x y h, h _ le_rfl]), succ]
  congr 1
  funext x
  apply Finset.expect_congr rfl
  intro d _
  rw [hf _ x (fun i hi => ite_eq_left hi)]
  simp

omit [Nonempty D] in
theorem sub (m : ℕ) (f g : (ℕ → S) → ℝ) :
    E start jump m f - E start jump m g = E start jump m (fun x => f x - g x) :=
  (Finset.expect_sub_distrib _ _ _).symm

theorem upper (m : ℕ) {f : (ℕ → S) → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) :
    E start jump m f ≤ a :=
  (Finset.expect_le_expect (fun w _ => h (run start jump m w))).trans_eq
    (Fintype.expect_const _)

theorem increment {k m : ℕ} (hm : k < m) (f : (ℕ → S) → S → ℝ) (hf : Past k f) :
    E start jump m (fun x => f x (x (k+1))) - E start jump m (fun x => f x (x k)) =
      E start jump m (fun x => (𝔼 d, f x (jump (x k) d)) - f x (x k)) := by
  rw [step start jump hm f hf, sub]

variable [TopologicalSpace S]

def law (m : ℕ) (clock : ℝ → ℕ) : ProbabilityMeasure (Raw ℝ S) :=
  empirical fun w => Raw.mk (fun t => run start jump m w (clock t))

theorem integral_law [T2Space S] (m : ℕ) (clock : ℝ → ℕ) (f : Raw ℝ S → ℝ) :
    (∫ x, f x ∂(law start jump m clock : Measure _)) =
      E start jump m (fun x => f (Raw.mk (fun t => x (clock t)))) :=
  empirical_integral _ _

end Walk
end FlagAreas.Construction
