module

public import FlagAreas.Gaussian.History

/-! Removing the endpoint weight under conditioning on the radial history. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching FlagAreas.Geometry FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n} {Z : ℝ → Ω → ℂ}
    {D : Directions n} {B : Cov n} {r : Fin n} {V : Frame n} {U : ℝ → Ω → Frame n}
    {u : Coord n} {b : ℝ} {k : Index n}
    {W : ℝ → Ω → ℂ} {E : Set Ω} {T : ℝ≥0}

omit m in
theorem discount_past (B : Cov n) (u : Coord n) (Y : ℝ → Ω → Coord n) (T : ℝ≥0) :
    Measurable[history Y T] (discount (cost B u Y) T) := by
  let G (t : ℝ) (x : Ω) : ℂ := ↑(cost B u Y t x)
  have H (s : ℝ) (hs : s ∈ Icc 0 (T:ℝ)) : Measurable[history Y T] (G s) :=
    Complex.measurable_ofReal.comp ((potential_meas B u).comp (past_meas Y hs.1 hs.2))
  let _ := history Y T
  have K : Measurable (version 0 G T) := measurable_const.sub
    ((drift_meas T.val_nonneg H).stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Ioc 0 (T:ℝ)))).measurable
  exact Complex.measurable_ofReal.comp (Real.measurable_exp.comp
    (Complex.measurable_re.comp K))

variable [IsProbabilityMeasure P]

theorem remove_weight_at (q : Paths P ℱ Y Z) (p : Paths P ℱ Y W)
    (heq : ∀ E, MeasurableSet[history Y T] E → Match P Y Z W u E T)
    (hw : Measurable[history Y T] (W T)) :
    P[Z T | history Y T] =ᵐ[P] W T := by
  let L (x : Ω) := mixed u (0 : Index n) (Y T x) 0
  have hm : Measurable[history Y T] L := by
    have H : Measurable (fun y => mixed u (0 : Index n) y 0) := by unfold mixed mode; fun_prop
    exact H.comp (past_meas Y T.val_nonneg le_rfl)
  have hl := (history_le q.radial T).trans (ℱ.le T)
  have hi : Integrable (Z T) P :=
    (integrable_const (1:ℝ)).mono' ((q.obs _ T.val_nonneg).mono (ℱ.le _) le_rfl).aestronglyMeasurable
      (q.paths.mono fun _ hx => (hx.2.2 _ T.val_nonneg).1)
  have he : basis u Y W 0 T =ᵐ[P] P[basis u Y Z 0 T | history Y T] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hl (q.integrable u 0 T.val_nonneg)
      (fun _ _ _ => (p.integrable u 0 T.val_nonneg).integrableOn) ?_ ?_
    · intro E hE _
      exact (heq E hE 0).symm
    · let _ := history Y T
      exact (hw.mul hm).stronglyMeasurable.aestronglyMeasurable
  have H := condExp_bilin_of_stronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ)
    hm.stronglyMeasurable (f := Z T) (q.integrable u 0 T.val_nonneg) hi
  filter_upwards [he.trans H] with x hx
  change W T x * L x = P[Z T | history Y T] x * L x at hx
  exact mul_right_cancel₀ (show L x ≠ 0 from
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) hx.symm

theorem remove_weight (q : Tests P ℱ Y Z u b) (p : Tests P ℱ Y W u b)
    (hy : ∀ t, 0 ≤ t → ∀ᵐ x ∂P, Simplex (Y t x))
    (init : Match P Y Z W u univ 0) (hw : Measurable[history Y T] (W T)) :
    P[Z T | history Y T] =ᵐ[P] W T := by
  exact remove_weight_at q.toPaths p.toPaths (fun _ he => init.past q p hy he) hw

end FlagAreas.Gaussian
