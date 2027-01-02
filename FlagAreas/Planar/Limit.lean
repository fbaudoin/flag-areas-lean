module

public import FlagAreas.Planar.Orthogonal

/-! The sum of the localized errors tends to zero in probability on arbitrary meshes. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Planar

open Lamperti Area
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ → Ω → Row n} {z : Row n} {s t T : ℝ} {a x : ℂ} {R : ℝ}

variable [IsProbabilityMeasure P]

def total (R : ℝ) (M : Mesh T) (Z : ℝ → Ω → Row n) (i : Fin n) (N : ℕ) (ω : Ω) :=
  errors R M (fun t => Z t ω i) N

theorem error_limit (p : Brownian P Z z) (i : Fin n) (ht : 0 ≤ T) (M : Mesh T)
    (hR : 0 ≤ R) : TendstoInMeasure P (total R M Z i) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ => h.trans_le measureReal_nonneg,?_⟩
  intro η hη
  let C := R^4 * (4 * gaussFourth)
  have hc : 0 ≤ C := mul_nonneg (by positivity)
    (mul_nonneg (by norm_num) (integral_nonneg fun _ => by positivity))
  let δ := ε^2 * η / (C*T+1)
  have hd : 0 < δ := by unfold δ;positivity
  have hb : C*δ*T < ε^2 * η := by
    have H := div_mul_cancel₀ (ε^2 * η) (show C*T+1 ≠ 0 by positivity)
    change δ * (C*T+1) = _ at H
    nlinarith
  filter_upwards [M.fine ht δ hd,M.finish] with N hf hN
  let u := M.time N
  let d (j : ℕ) := step R Z i (u j) (u (j+1))
  have hm (j : ℕ) : Measurable (d j) := step_meas p i (M.nonneg ht N _) (M.step ht N j) R
  obtain ⟨hi,he⟩ := squared_sum (P := P) hm (fun j ω => bound R _ _)
    (fun j k hj => orthogonal p i (M.nonneg ht N k) (M.step ht N k)
      (M.nonneg ht N j) (M.step ht N j) (M.mono ht N (Nat.succ_le_of_lt hj)) R) (M.size N)
  have H : (∫ ω, total R M Z i N ω ^ 2 ∂P) ≤ C*δ*T := by
    refine he.trans_le ?_
    have hsum : ∑ j ∈ Finset.range (M.size N), C*δ*(u (j+1)-u j) = C*δ*T := by
      rw [← Finset.mul_sum,Finset.sum_range_sub]
      unfold u
      rw [hN,M.start,sub_zero]
    rw [← hsum]
    refine Finset.sum_le_sum fun j hj => ?_
    have h := hf j (Finset.mem_range.mp hj)
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (M.step ht N j))] at h
    refine (second p i (M.nonneg ht N j) (M.step ht N j) hR).trans ?_
    rw [sq,mul_assoc C δ]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr (M.step ht N j))) hc
  apply (mul_lt_mul_iff_right₀ (show 0 < ε^2 by positivity)).mp
  refine lt_of_le_of_lt ?_ (H.trans_lt hb)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg ε)).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi (ε^2))
  intro ω hω
  change ε ≤ ‖total R M Z i N ω - 0‖ at hω
  rw [sub_zero,Real.norm_eq_abs] at hω
  change ε^2 ≤ total R M Z i N ω ^ 2
  rw [← sq_abs (total _ _ _ _ _ _)]
  exact pow_le_pow_left₀ hε.le hω _

end FlagAreas.Planar
