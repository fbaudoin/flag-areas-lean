module

public import FlagAreas.Maximal
public import FlagAreas.JointProblem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A logarithmic barrier for non-exit of the Jacobi coordinates. -/

open MeasureTheory Set Filter Topology
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}

def barrier (δ y : ℝ) : ℝ := -Real.log (δ + y)

theorem barrier_generator (d : ℝ) {δ y : ℝ} (h : 0 < δ + y) :
    radialGenerator d (barrier δ) y =
      2 * (d * y / (δ + y) - δ * (1 - y) / (δ + y)^2) := by
  have H (s : ℝ) (hs : 0 < δ + s) :
      deriv (barrier δ) s = -(1 / (δ + s)) :=
    (((hasDerivAt_id' s).const_add δ).log hs.ne').neg.deriv
  have he : deriv (barrier δ) =ᶠ[𝓝 y] fun s => -(1 / (δ + s)) := by
    filter_upwards [((continuous_const.add continuous_id).continuousAt
      (x := y)).eventually (lt_mem_nhds h)] with s hs using H s hs
  have D : HasDerivAt (fun s => -(1 / (δ + s))) (1 / (δ + y)^2) y := by
    convert ((hasDerivAt_const y (1 : ℝ)).div ((hasDerivAt_id' y).const_add δ) h.ne').neg using 1
    ring
  rw [radialGenerator, he.deriv_eq, D.deriv, H y h]
  field_simp
  ring

theorem barrier_drift_le {d δ y : ℝ} (hd : 0 ≤ d) (hδ : 0 < δ) (hy : y ∈ Icc (0 : ℝ) 1) :
    radialGenerator d (barrier δ) y ≤ 2 * d := by
  have hp := add_pos_of_pos_of_nonneg hδ hy.1
  rw [barrier_generator d hp]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (sub_le_self _ (div_nonneg (mul_nonneg hδ.le (sub_nonneg.mpr hy.2))
    (sq_nonneg _))).trans
  exact (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hδ.le) hd)

omit m in
private theorem barrier_major {d δ : ℝ} (hd : 0 ≤ d) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    {Y : ℝ → Ω → ℝ} (ω : Ω) (hy : ContinuousOn (fun s => Y s ω) (Ici 0))
    (box : ∀ s, 0 ≤ s → Y s ω ∈ Icc (0 : ℝ) 1)
    (T : ℝ≥0) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
    max 0 (barrier δ (Y s ω)) ≤
      compensated (fun t w => barrier δ (Y t w))
        (fun t w => radialGenerator d (barrier δ) (Y t w)) s ω + (1 + 2 * d * T) := by
  let G (t : ℝ) := radialGenerator d (barrier δ) (Y (max t 0) ω)
  have hc : Continuous (fun t : ℝ => Y (max t 0) ω) :=
    hy.comp_continuous (by fun_prop) (fun t => le_max_right _ _)
  have hp (t : ℝ) := add_pos_of_pos_of_nonneg hδ.1 (box _ (le_max_right t 0)).1
  have hg : Continuous G := by
    unfold G
    simp_rw [fun t => barrier_generator d (hp t)]
    have hn (t : ℝ) := (hp t).ne'
    have hsq (t : ℝ) := pow_ne_zero 2 (hn t)
    exact continuous_const.mul (((continuous_const.mul hc).div (continuous_const.add hc) hn).sub
      ((continuous_const.mul (continuous_const.sub hc)).div ((continuous_const.add hc).pow 2) hsq))
  have I : (∫ t in (0 : ℝ)..s, G t) ≤ 2 * d * T := by
    apply (intervalIntegral.integral_mono_on hs.1 (hg.intervalIntegrable _ _)
      (intervalIntegrable_const (c := 2 * d)) (fun t _ =>
        barrier_drift_le hd hδ.1 (box _ (le_max_right t 0)))).trans
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
  have hlog := Real.log_le_sub_one_of_pos
    (add_pos_of_pos_of_nonneg hδ.1 (box s hs.1).1)
  change max 0 (-Real.log (δ + Y s ω)) ≤
    -Real.log (δ + Y s ω) - (∫ t in (0 : ℝ)..s, G t) + (1 + 2 * d * T)
  exact max_le (by linarith [hδ.2, (box s hs.1).2]) (by linarith)

/-- The probability of a zero before a fixed horizon is zero. No
measurability of a first hitting time is needed. -/
theorem radial_no_hit {Y : ℝ → Ω → ℝ} {d x : ℝ} (hd : 0 ≤ d) (hx : 0 < x)
    (init : ∀ᵐ ω ∂P, Y 0 ω = x)
    (paths : ∀ᵐ ω ∂P, ContinuousOn (fun s => Y s ω) (Ici 0) ∧
      ∀ s, 0 ≤ s → Y s ω ∈ Icc (0 : ℝ) 1)
    (tests : ∀ δ : ℝ, 0 < δ → LocalTest P ℱ (fun t ω => barrier δ (Y t ω))
      (fun t ω => radialGenerator d (barrier δ) (Y t ω)))
    (T : ℝ≥0) : P {ω | ∃ t ∈ Icc (0 : ℝ) T, Y t ω = 0} = 0 := by
  let S := {ω | ∃ t ∈ Icc (0 : ℝ) T, Y t ω = 0}
  let C := 1 + 2 * d * (T : ℝ)
  suffices B : ∀ r : ℝ, 0 ≤ r → r * P.real S ≤ -Real.log x + C by
    refine (measureReal_eq_zero_iff (measure_ne_top P S)).mp ?_
    by_contra hne
    have hpos : 0 < P.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    obtain ⟨r, hr⟩ := exists_gt (max 0 ((-Real.log x + C) / P.real S))
    exact (not_lt.mpr (B r (lt_of_le_of_lt (le_max_left _ _) hr).le))
      ((div_lt_iff₀ hpos).mp (lt_of_le_of_lt (le_max_right _ _) hr))
  intro r hr
  let δ := Real.exp (-(r + 1))
  have hδ : δ ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
  have H := (tests δ hδ.1).maximal (C := C) (f₀ := barrier δ x) hr T
    (init.mono fun ω h => congrArg (barrier δ) h)
    (paths.mono fun ω h => (continuousOn_const.add h.1).log
      (fun t ht => (add_pos_of_pos_of_nonneg hδ.1 (h.2 t ht).1).ne') |>.neg)
    (paths.mono fun ω h => barrier_major hd hδ ω h.1 h.2 T)
  apply le_trans _ (H.trans (add_le_add_left
    (neg_le_neg (Real.log_le_log hx (le_add_of_nonneg_left hδ.1.le))) _))
  apply mul_le_mul_of_nonneg_left _ hr
  refine measureReal_mono ?_ (measure_ne_top P _)
  rintro ω ⟨t, ht, he⟩
  refine ⟨t, ht, ?_⟩
  simp [barrier, he, δ]

/-- Simultaneous positivity for all real times, obtained using integer horizons. -/
theorem radial_nonexit {Y : ℝ → Ω → ℝ} {d x : ℝ} (hd : 0 ≤ d) (hx : 0 < x)
    (init : ∀ᵐ ω ∂P, Y 0 ω = x)
    (paths : ∀ᵐ ω ∂P, ContinuousOn (fun s => Y s ω) (Ici 0) ∧
      ∀ s, 0 ≤ s → Y s ω ∈ Icc (0 : ℝ) 1)
    (tests : ∀ δ : ℝ, 0 < δ → LocalTest P ℱ (fun t ω => barrier δ (Y t ω))
      (fun t ω => radialGenerator d (barrier δ) (Y t ω))) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → 0 < Y t ω := by
  have H (N : ℕ) : ∀ᵐ ω ∂P, ¬∃ t ∈ Icc (0 : ℝ) (N : ℝ≥0), Y t ω = 0 := by
    simpa [ae_iff, and_assoc] using radial_no_hit hd hx init paths tests (N : ℝ≥0)
  filter_upwards [paths, ae_all_iff.mpr H] with ω h hω
  intro t ht
  obtain ⟨N, hN⟩ := exists_nat_ge t
  exact lt_of_le_of_ne (h.2 t ht).1 fun he => hω N
    ⟨t, ⟨ht, by simpa using hN⟩, he.symm⟩

variable {n : ℕ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}

/-- Continuous paths in the closed box. Positivity is required only at time zero. -/
structure ClosedPaths (P : Measure Ω) (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) : Prop where
  radial : ∀ t j, Measurable fun ω => Y t ω j
  angle : ∀ t, Measurable (A t)
  paths : ∀ᵐ ω ∂P, (∀ j, ContinuousOn (fun t => Y t ω j) (Ici 0)) ∧
    ContinuousOn (fun t => A t ω) (Ici 0) ∧ ∀ t, 0 ≤ t → ∀ j, Y t ω j ∈ Icc (0 : ℝ) 1

theorem barrier_smooth (j : Fin n) {δ : ℝ} (hδ : 0 < δ)
    (z : Coord n × Coord n) (hz : ∀ i, 0 < z.1 i) :
    ContDiffAt ℝ 2 (fun p : Coord n × Coord n => (barrier δ (p.1 j) : ℂ)) z := by
  have hc : ContDiffAt ℝ 2 (fun p : Coord n × Coord n => δ + p.1 j) z := by fun_prop
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
    (hc.log (add_pos hδ (hz j)).ne').neg

omit [IsProbabilityMeasure P] in
theorem JointProblem.barrier_test (p : JointProblem P ℱ Y A) (j : Fin n)
    (δ : ℝ) (hδ : 0 < δ) :
    LocalTest P ℱ (fun t ω => barrier δ (Y t ω j))
      (fun t ω => radialGenerator (n - 1 : ℝ) (barrier δ) (Y t ω j)) := by
  have H := p (fun y _ => (barrier δ (y j) : ℂ)) (barrier_smooth j hδ)
  simp_rw [jointGenerator_radial (barrier δ)] at H
  exact LocalTest.of_complex H

theorem ClosedPaths.interior_of_barrier (p : ClosedPaths P Y A)
    (hn : 2 ≤ n) {x : Coord n} (hx : ∀ j, 0 < x j)
    (init : ∀ᵐ ω ∂P, Y 0 ω = x)
    (test : ∀ (j : Fin n) (δ : ℝ), 0 < δ →
      LocalTest P ℱ (fun t ω => barrier δ (Y t ω j))
        (fun t ω => radialGenerator (n - 1 : ℝ) (barrier δ) (Y t ω j))) :
    InteriorPaths P Y A := by
  have hd : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have pos (j : Fin n) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → 0 < Y t ω j :=
    radial_nonexit (Y := fun t ω => Y t ω j) hd (hx j)
      (init.mono fun ω h => congrFun h j)
      (p.paths.mono fun ω h => ⟨h.1 j, fun t ht => h.2.2 t ht j⟩) (test j)
  refine ⟨p.radial, p.angle, ?_⟩
  filter_upwards [p.paths, ae_all_iff.mpr pos] with ω h hpos
  exact ⟨h.1, h.2.1, fun t ht j => ⟨hpos j t ht, (h.2.2 t ht j).2⟩⟩

theorem JointProblem.interior (problem : JointProblem P ℱ Y A)
    (hn : 2 ≤ n) {x : Coord n} (hx : ∀ j, 0 < x j)
    (init : ∀ᵐ ω ∂P, Y 0 ω = x) (p : ClosedPaths P Y A) :
    InteriorPaths P Y A :=
  p.interior_of_barrier hn hx init problem.barrier_test

theorem area_limit_of_closed_paths (hn : 2 ≤ n) {x : Coord n} (hx : ∀ j, 0 < x j)
    (P : ProbabilityMeasure Ω) (p : ClosedPaths P Y A)
    (init : ∀ᵐ ω ∂(P : Measure Ω), Y 0 ω = x ∧ A 0 ω = 0)
    (problem : JointProblem P ℱ Y A) :
    Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) :=
  area_limit_of_joint_problem hn hx P
    (problem.interior hn hx (init.mono fun _ h => h.1) p) init problem

end FlagAreas
