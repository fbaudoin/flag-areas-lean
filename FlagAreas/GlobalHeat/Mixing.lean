module

public import FlagAreas.GlobalHeat.Bounds

/-! A uniform geometric convergence estimate for the Berger heat kernel. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.GlobalHeat

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge Spectral
open scoped FlagAreas.Normal
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}


open Spherical
open FlagAreas.Normal (haar)
open Matrix
variable {r : Fin n} {V W : Frame n}

theorem contraction (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hs : 0 < s)
    (hz : OnSphere z) (hy : OnSphere y) {c D : ℝ}
    (hc : ∀ w, OnSphere w → c ≤ kernel b t z w)
    (hD : ∀ w, OnSphere w → |kernel b s y w - 1| ≤ D) :
    |kernel b (t+s) z y - 1| ≤ (1-c) * D := by
  have := Doob.normalized_prob (n := n) (by omega)
  let μ := normalized n
  let f := kernel b t z
  let g := kernel b s y
  have hf : Integrable f μ := integrable hn hb ht hz
  have hg : Integrable g μ := integrable hn hb hs hy
  have hp : Integrable (fun w => f w * g w) μ := prod_integrable hn hb ht hs hz hy
  have H : (∫ w, (f w - c) * (g w - 1) ∂μ) = kernel b (t+s) z y - 1 := by
    simp_rw [sub_mul,mul_sub,mul_one]
    have ha : Integrable (fun w => f w * g w - f w) μ := hp.sub hf
    have he : Integrable (fun w => c * g w - c) μ := (hg.const_mul c).sub (integrable_const c)
    rw [integral_sub ha he,
      integral_sub hp hf,integral_sub (hg.const_mul c) (integrable_const c),
      integral_const_mul,integral_const]
    simp only [f,g,μ,compose hn hb ht hs hz hy,integral hn hb ht hz,integral hn hb hs hy,
      probReal_univ,one_smul,mul_one,sub_self,sub_zero]
  rw [← H,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hf.sub (integrable_const c)).mul_const D) ?_).trans ?_
  · filter_upwards [sphere_ae (n := n) (by omega)] with w hw
    have hu : 0 ≤ f w - c := sub_nonneg.mpr (hc w hw)
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hu,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hD w hw) hu
  simp only [Pi.sub_apply]
  rw [integral_mul_const,integral_sub hf (integrable_const c),integral_const]
  simp [μ,f,integral hn hb ht hz]

theorem geometric (hn : 2 ≤ n) (hb : b ≠ 0) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ (k : ℕ) (t : ℝ), k+1 ≤ t →
      ∀ z y : Row n, OnSphere z → OnSphere y → |kernel b t z y - 1| ≤ q^k * C := by
  obtain ⟨c,C,hc,hc',hC,h⟩ := bounds (n := n) hn hb zero_lt_one
  refine ⟨C+1,1-c,by positivity,by linarith,by linarith,?_⟩
  intro k
  induction k with
  | zero =>
    intro t ht z y hz hy
    simp only [Nat.cast_zero,zero_add] at ht
    rw [pow_zero,one_mul]
    have H (w : Row n) (hw : OnSphere w) : |kernel b 1 y w - 1| ≤ C+1 := by
      have := h y w hy hw
      rw [abs_le]
      constructor <;> linarith
    rcases ht.eq_or_lt with rfl|ht
    · rw [symmetric hn hb zero_lt_one hy hz]
      exact H _ hz
    have H' := contraction hn hb (sub_pos.mpr ht) zero_lt_one hz hy
      (fun w hw => (positive hn hb (sub_pos.mpr ht) hz hw).le) H
    simpa only [sub_add_cancel,sub_zero,one_mul] using H'
  | succ k ih =>
    intro t ht z y hz hy
    rw [Nat.cast_succ] at ht
    have ht' : (k : ℝ)+1 ≤ t-1 := by linarith
    have hu : 0 < t-1 := lt_of_lt_of_le (by positivity) ht'
    have H := contraction hn hb zero_lt_one hu hz hy (fun w hw => (h z w hz hw).1)
      (ih _ ht' y · hy)
    rw [add_sub_cancel] at H
    rw [pow_succ',mul_assoc]
    exact H

end FlagAreas.GlobalHeat
