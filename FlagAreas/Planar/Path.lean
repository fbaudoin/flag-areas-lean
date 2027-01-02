module

public import FlagAreas.Planar.Error

/-! A deterministic comparison of integral sums and the continuous argument lift. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Planar

open Area
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ → Ω → Row n} {z : Row n} {s t T : ℝ} {a x : ℂ} {R : ℝ}

def scale (R : ℝ) (x : ℂ) := if ‖x⁻¹‖ ≤ R then x⁻¹ else 0

theorem scale_bound (hR : 0 ≤ R) (x : ℂ) : ‖scale R x‖ ≤ R := by
  unfold scale
  split_ifs with h
  · exact h
  simpa

theorem scale_meas (R : ℝ) : Measurable (scale R) := by
  unfold scale
  exact Measurable.ite (measurableSet_le measurable_inv.norm measurable_const) measurable_inv
    measurable_const

def correction (R : ℝ) (x d : ℂ) := err (d * scale R x)

def form (x d : ℂ) := (d * x⁻¹).im

theorem form_eq (x d : ℂ) :
    (form x d : ℂ) = (conj x * d - x * conj d) / (2 * Complex.I * ↑(‖x‖^2)) := by
  by_cases h : x = 0
  · simp [form,h]
  rw [form,Complex.im_eq_sub_conj,mul_comm d,map_mul,map_inv₀,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  have h' : conj x ≠ 0 := by simpa using h
  field_simp

def sum (M : Mesh T) (X : ℝ → ℂ) (N : ℕ) :=
  ∑ j ∈ Finset.range (M.size N), form (X (M.time N j)) (X (M.time N (j+1)) - X (M.time N j))

def errors (R : ℝ) (M : Mesh T) (X : ℝ → ℂ) (N : ℕ) :=
  ∑ j ∈ Finset.range (M.size N), correction R (X (M.time N j))
    (X (M.time N (j+1)) - X (M.time N j))

theorem compare (ht : 0 ≤ T) (M : Mesh T) {X : ℝ → ℂ}
    (hc : ContinuousOn X (Ici 0)) (hne : ∀ t, 0 ≤ t → X t ≠ 0) :
    ∀ᶠ R : ℕ in atTop, ∀ᶠ N in atTop,
      sum M X N + errors R M X N = increment X T := by
  obtain ⟨L,hL,_,he⟩ := log_lift hc hne
  have he' : ∀ s ∈ Icc 0 T, Complex.exp (L s) = X s := fun s h => he s h.1
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hc.mono (show Icc 0 T ⊆ Ici 0 from Icc_subset_Ici_self)).inv₀ (fun x hx => hne x hx.1))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C),
    eventually_gt_atTop 0] with R hR hr
  have hr' : 0 < (R : ℝ) := by positivity
  filter_upwards [M.angle_eventually ht hL.continuousOn he',
    M.small ht (hc.mono Icc_subset_Ici_self) (show 0 < 1 / 2 / (R:ℝ) by positivity)] with N hN h
  rw [increment_eq ht hL.continuousOn he',← hN,sum,errors,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h' := h j (Finset.mem_range.mp hj) _ (right_mem_Icc.mpr (M.step ht N j))
  rw [dist_eq_norm,lt_div_iff₀ hr'] at h'
  have hu : ‖(X (M.time N j))⁻¹‖ ≤ (R:ℝ) :=
    (hC _ (M.mem ht (Finset.mem_range.mp hj).le)).trans hR
  have ha := (mul_le_mul_of_nonneg_left hu
    (norm_nonneg (X (M.time N (j+1)) - X (M.time N j)))).trans h'.le
  rw [form,correction,scale,ite_eq_left hu,err,ite_eq_left (by rw [norm_mul];exact ha),
    add_sub_cancel,Complex.log_im,sub_mul,mul_inv_cancel₀ (hne _ (M.nonneg ht N j)),
    add_sub_cancel,div_eq_mul_inv]

end FlagAreas.Planar
