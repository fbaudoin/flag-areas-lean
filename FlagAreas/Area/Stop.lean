module

public import FlagAreas.Area.Drift

/-! Stop a real sum as soon as its absolute value exceeds one.
The square increment is a linear combination of the step and its square,
with both coefficients in a fixed compact space. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Patching
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Area

abbrev Coeff := Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1

def coeff (y : ℝ) : Coeff :=
  if h : |y| ≤ 1 then (⟨y, abs_le.mp h⟩, ⟨1, zero_le_one, le_rfl⟩)
  else (⟨0, by norm_num⟩, ⟨0, le_rfl, zero_le_one⟩)

theorem coeff_measurable : Measurable coeff := by
  have ha : Measurable (fun y : ℝ => if |y| ≤ 1 then y else 0) :=
    Measurable.ite (measurableSet_le (continuous_id.abs.measurable : Measurable (fun y : ℝ => |y|)) measurable_const)
      measurable_id measurable_const
  have hb : Measurable (fun y : ℝ => if |y| ≤ 1 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le (continuous_id.abs.measurable : Measurable (fun y : ℝ => |y|)) measurable_const)
      measurable_const measurable_const
  have h1 : Measurable (fun y => (coeff y).1) := by
    apply Measurable.subtype_mk (f := fun y => (coeff y).1.val)
    convert ha using 1
    ext y
    unfold coeff; split <;> simp_all
  have h2 : Measurable (fun y => (coeff y).2) := by
    apply Measurable.subtype_mk (f := fun y => (coeff y).2.val)
    convert hb using 1
    ext y
    unfold coeff; split <;> simp_all
  exact h1.prodMk h2

def stepSquare (c : Coeff) (v : ℝ) : ℝ := 2 * c.1.val * v + c.2.val * v^2

theorem stepSquare_eq (y v : ℝ) :
    stepSquare (coeff y) v = (y + if |y| ≤ 1 then v else 0)^2 - y^2 := by
  unfold stepSquare coeff
  split <;> simp; ring

def stop (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => stop u j + if |stop u j| ≤ 1 then u j else 0

theorem stop_bound (u : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C) (h : ∀ j, |u j| ≤ C) (j : ℕ) :
    |stop u j| ≤ 1 + C := by
  induction j with
  | zero => simp [stop]; linarith
  | succ j ih =>
    rw [stop]
    split
    · exact (abs_add_le _ _).trans (add_le_add (by assumption) (h _))
    · simpa

theorem stop_or (u : ℕ → ℝ) (N : ℕ) :
    stop u N = ∑ j ∈ Finset.range N, u j ∨ 1 < |stop u N| := by
  induction N with
  | zero => simp [stop]
  | succ N ih =>
    rw [stop, Finset.sum_range_succ]
    by_cases h : |stop u N| ≤ 1
    · exact Or.inl (by rw [ite_eq_left h, ih.resolve_right h.not_gt])
    · exact Or.inr (by rw [ite_eq_right h, add_zero]; exact not_le.mp h)

theorem stop_square (u : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, stepSquare (coeff (stop u j)) (u j) = (stop u N)^2 := by
  have he (j : ℕ) : stepSquare (coeff (stop u j)) (u j) =
      (stop u (j+1))^2 - (stop u j)^2 := by rw [stepSquare_eq, stop]
  simp_rw [he]
  rw [Finset.sum_range_sub (fun j => (stop u j)^2)]
  simp [stop]

variable {Ω S : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 m}
    {U : ℝ → Ω → S} {T : ℝ} {F : S → S → ℝ}

def increments (F : S → S → ℝ) (U : ℝ → Ω → S) {T : ℝ} (M : Mesh T) (N : ℕ) (ω : Ω) (j : ℕ) :=
  F (U (M.time N j) ω) (U (M.time N (j+1)) ω)

def stopped (F : S → S → ℝ) (U : ℝ → Ω → S) {T : ℝ} (M : Mesh T) (N j : ℕ) (ω : Ω) :=
  stop (increments F U M N ω) j

theorem stopped_measurable [MetricSpace S] (M : Mesh T) (ht : 0 ≤ T)
    (hu : ∀ t, 0 ≤ t → StronglyMeasurable[ℱ t.toNNReal] (U t))
    (hf : Continuous (Function.uncurry F)) (N j : ℕ) :
    Measurable[ℱ (M.time N j).toNNReal] (stopped F U M N j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have hst := ℱ.mono (Real.toNNReal_mono (M.step ht N j))
    have h0 (k : ℕ) : 0 ≤ M.time N k := M.nonneg ht _ _
    have hs := (hu _ (h0 j)).mono hst
    have he := hu _ (h0 (j+1))
    have hm := ih.mono hst le_rfl
    let _ := ℱ (M.time N (j+1)).toNNReal
    exact hm.add (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const)
      (hf.comp_stronglyMeasurable (hs.prodMk he)).measurable measurable_const)

end FlagAreas.Area
