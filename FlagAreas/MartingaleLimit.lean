module

public import FlagAreas.Localization
public import FlagAreas.WeightedIdentity

/-! The area limit for continuous solutions of the radial and angular martingale tests. -/

open Filter Topology MeasureTheory Set Complex
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas

variable {Ω : Type*} [m : MeasurableSpace Ω] {n : ℕ}
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 m}
  {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}

/-- Continuity and non-exit apply on one full probability event for all times. -/
structure InteriorPaths (P : Measure Ω) (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) : Prop where
  radial : ∀ t j, Measurable fun ω => Y t ω j
  angle : ∀ t, Measurable (A t)
  paths : ∀ᵐ ω ∂P, (∀ j, ContinuousOn (fun t => Y t ω j) (Ici 0)) ∧
    ContinuousOn (fun t => A t ω) (Ici 0) ∧ ∀ t, 0 ≤ t → ∀ j, Y t ω j ∈ Ioc (0 : ℝ) 1

/-- The two test families needed for the limit theorem. -/
structure AreaTests (P : Measure Ω) (ℱ : Filtration ℝ≥0 m)
    (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) : Prop where
  powers : ∀ (j : Fin n) (k : ℕ), LocalTest P ℱ
    (fun t ω => (1 - Y t ω j) ^ (k + 1))
    (fun t ω => radialGenerator (n - 1 : ℝ) (fun y => (1 - y) ^ (k + 1)) (Y t ω j))
  modes : ∀ v, LocalTest P ℱ (fun t ω => mode v (Y t ω) (A t ω))
    (fun t ω => jointGenerator (mode v) (Y t ω) (A t ω))

theorem InteriorPaths.power_test (p : InteriorPaths P Y A) (d : ℝ) (j : Fin n) (k : ℕ) :
    BoundedTest P (fun t ω => (1 - Y t ω j) ^ (k + 1))
      (fun t ω => radialGenerator d (fun y => (1 - y) ^ (k + 1)) (Y t ω j)) := by
  let g := radialGenerator d (fun y => (1 - y) ^ (k + 1))
  have hg : Continuous g := by
    change Continuous (fun x => radialGenerator d (fun y => (1 - y) ^ (k + 1)) x)
    simp_rw [radialGenerator_power]
    fun_prop
  refine ⟨fun t _ => ?_, fun t _ => ?_, ?_, ?_⟩
  · have := p.radial t j
    fun_prop
  · exact (hg.measurable.comp (p.radial t j)).aestronglyMeasurable
  · exact p.paths.mono fun ω h => hg.comp_continuousOn (h.1 j)
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hg.continuousOn
    refine ⟨max 1 C, le_trans zero_le_one (le_max_left _ _), ?_⟩
    filter_upwards [p.paths] with ω h
    intro t ht
    obtain ⟨h0, h1⟩ := h.2.2 t ht j
    refine ⟨?_, (hC _ ⟨h0.le, h1⟩).trans (le_max_right _ _)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr h1) _)]
    exact (pow_le_one₀ (sub_nonneg.mpr h1) (sub_le_self _ h0.le)).trans (le_max_left _ _)

theorem mode_norm_le (v y a : Coord n) (hy : ∀ j, y j ∈ Ioc (0 : ℝ) 1) :
    ‖mode v y a‖ ≤ 1 := by
  rw [mode_eq _ _ _ (fun j => (hy j).1), norm_mul, norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  have hn (j : Fin n) : 0 ≤ y j ^ (|v j| / 2) := Real.rpow_nonneg (hy j).1.le _
  rw [abs_of_nonneg (Finset.prod_nonneg (fun j _ => hn j))]
  exact (Finset.prod_le_prod₀ (fun j _ => hn j) (g := fun _ => (1 : ℝ))
    (fun j _ => Real.rpow_le_one (hy j).1.le (hy j).2 (by positivity))).trans_eq (by simp)

/-- The eigenvalue need only be finite for a fixed frequency. -/
theorem InteriorPaths.eigen_test (p : InteriorPaths P Y A) (v : Coord n)
    (G : Coord n → Coord n → ℂ) (b : ℝ)
    (eig : ∀ x a, (∀ j, 0 < x j) → G x a = mode v x a * ↑(-b)) :
    BoundedTest P (fun t ω => mode v (Y t ω) (A t ω))
      (fun t ω => G (Y t ω) (A t ω)) := by
  have hm (t : ℝ) : Measurable fun ω => mode v (Y t ω) (A t ω) := by
    have hr := p.radial t
    have ha := p.angle t
    unfold mode
    fun_prop
  refine ⟨fun t _ => (hm t).aestronglyMeasurable, ?_, ?_, ?_⟩
  · intro t ht
    apply ((hm t).mul (measurable_const (a := ((-b : ℝ) : ℂ)))).aestronglyMeasurable.congr
    filter_upwards [p.paths] with ω h
    exact (eig _ _ (fun j => (h.2.2 t ht j).1)).symm
  · filter_upwards [p.paths] with ω h
    have hc : ContinuousOn (fun t => mode v (Y t ω) (A t ω)) (Ici 0) := by
      have hl (j : Fin n) := (h.1 j).log (fun t ht => (h.2.2 t ht j).1.ne')
      have ha := h.2.1
      unfold mode
      fun_prop
    exact (hc.mul continuousOn_const).congr fun t ht =>
      eig _ _ (fun j => (h.2.2 t ht j).1)
  · refine ⟨max 1 ‖(-b : ℝ)‖, le_trans zero_le_one (le_max_left _ _), ?_⟩
    filter_upwards [p.paths] with ω h
    intro t ht
    have H := mode_norm_le v _ (A t ω) (h.2.2 t ht)
    refine ⟨H.trans (le_max_left _ _), ?_⟩
    rw [eig _ _ (fun j => (h.2.2 t ht j).1), norm_mul, Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) H).trans (le_max_right _ _)

theorem InteriorPaths.mode_test (p : InteriorPaths P Y A) (v : Coord n) :
    BoundedTest P (fun t ω => mode v (Y t ω) (A t ω))
      (fun t ω => jointGenerator (mode v) (Y t ω) (A t ω)) := by
  exact p.eigen_test v _ _ (jointGenerator_mode v)

theorem AreaTests.modeEquation [IsProbabilityMeasure P] (tests : AreaTests P ℱ Y A)
    (p : InteriorPaths P Y A) : ModeEquation P Y A :=
  fun v t ht => (tests.modes v).dynkin (p.mode_test v) t ht

/-- Weak convergence for any continuous interior process satisfying the two
families of localized martingale tests. No expectation equation is assumed. -/
theorem area_limit_of_martingales (hn : 2 ≤ n) {x : Coord n} (hx : ∀ j, 0 < x j)
    (P : ProbabilityMeasure Ω) (p : InteriorPaths P Y A)
    (init : ∀ᵐ ω ∂(P : Measure Ω), Y 0 ω = x ∧ A 0 ω = 0)
    (tests : AreaTests P ℱ Y A) :
    Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  refine area_limit_of_equations hn hx P A Y p.angle p.radial init
    (fun t ht => p.paths.mono fun ω h => h.2.2 t ht) ?_ (tests.modeEquation p)
  intro j k t ht
  exact ((tests.powers j k).dynkin (p.power_test _ j k) t ht.le).hasDerivAt
    (Ici_mem_nhds ht)

end FlagAreas
