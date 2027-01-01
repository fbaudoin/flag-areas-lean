module

public import FlagAreas.MartingaleLimit

/-! A single martingale problem on the open coordinate domain. -/

open MeasureTheory Set Filter Function Complex Topology
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas

variable {Ω : Type*} [m : MeasurableSpace Ω] {n : ℕ}
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 m}
  {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}

theorem LocalTest.of_complex {F G : ℝ → Ω → ℝ}
    (loc : LocalTest P ℱ (fun t ω => (F t ω : ℂ)) (fun t ω => (G t ω : ℂ))) :
    LocalTest P ℱ F G := by
  obtain ⟨τ, hτ, hm⟩ := loc
  refine ⟨τ, hτ, fun k => ?_⟩
  let M (t : ℝ≥0) (ω : Ω) := compensated F G (min t (τ k ω) : ℝ≥0) ω
  have H : Martingale (fun t ω => (M t ω : ℂ)) ℱ P := by
    simpa only [M, compensated, accumulated, intervalIntegral.integral_ofReal, ofReal_sub]
      using hm k
  constructor
  · intro t
    simpa [M] using (Complex.continuous_re.comp_stronglyMeasurable (H.stronglyMeasurable t))
  · intro i j hij
    have hc := Complex.reCLM.comp_condExp_comm (m := ℱ i) (H.integrable j)
    simp only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] at hc
    exact hc.symm.trans ((H.condExp_ae_eq hij).mono fun ω he => by
      simpa [M] using congrArg Complex.re he)

@[fun_prop] private lemma smooth_cast (x : ℝ) : ContDiffAt ℝ 2 Complex.ofReal x :=
  Complex.ofRealCLM.contDiff.contDiffAt

theorem mode_smooth (v : Coord n) (p : Coord n × Coord n) (h : ∀ j, 0 < p.1 j) :
    ContDiffAt ℝ 2 (uncurry (mode v)) p := by
  have hl (j : Fin n) : ContDiffAt ℝ 2
      (fun z : Coord n × Coord n => Real.log (z.1 j)) p :=
    (show ContDiffAt ℝ 2 (fun z : Coord n × Coord n => z.1 j) p by fun_prop).log (h j).ne'
  unfold Function.uncurry mode
  fun_prop

/-- Smooth complex tests throughout the positive orthant. The operator
uses ambient derivatives, including the redundant last coordinate. -/
def JointProblem (P : Measure Ω) (ℱ : Filtration ℝ≥0 m)
    (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) : Prop :=
  ∀ f : Coord n → Coord n → ℂ,
    (∀ p : Coord n × Coord n, (∀ j, 0 < p.1 j) → ContDiffAt ℝ 2 (uncurry f) p) →
    LocalTest P ℱ (fun t ω => f (Y t ω) (A t ω))
      (fun t ω => jointGenerator f (Y t ω) (A t ω))

private theorem D_single (g : ℝ → ℂ) (i j : Fin n) (x : Coord n) :
    D i (fun y => g (y j)) x = if i = j then deriv g (x j) else 0 := by
  by_cases h : i = j
  · subst i; simp [D]
  · simp [D, h, Ne.symm h]

private theorem DD_single (g : ℝ → ℂ) (i j k : Fin n) (x : Coord n) :
    D k (D i (fun y => g (y j))) x =
      if i = j ∧ k = j then deriv (deriv g) (x j) else 0 := by
  by_cases h : i = j
  · have H : D i (fun y => g (y j)) = fun y => deriv g (y j) :=
      funext fun y => by rw [D_single, ite_eq_left h]
    rw [H, D_single]
    simp [h]
  · have H : D i (fun y => g (y j)) = fun _ => 0 :=
      funext fun y => by rw [D_single, ite_eq_right h]
    rw [H]
    simp [D, h]

theorem jointGenerator_single (g : ℝ → ℂ) (j : Fin n) (x a : Coord n) :
    jointGenerator (fun y _ => g (y j)) x a =
      ↑(2 * x j * (1 - x j)) * deriv (deriv g) (x j) +
      ↑(2 * (1 - (n : ℝ) * x j)) * deriv g (x j) := by
  have Z (i k : Fin n) : D k (D i (fun _ => g (x j))) a = 0 := by simp [D]
  unfold jointGenerator
  simp_rw [Z, DD_single, D_single]
  rw [Finset.sum_eq_single j, Finset.sum_eq_zero (s := Finset.univ)]
  · simp
  · intro i _
    apply Finset.sum_eq_zero
    intro k hk
    have h : ¬(i = j ∧ k = j) := fun ⟨hi,hk'⟩ => (Finset.mem_erase.mp hk).1 (hk'.trans hi.symm)
    simp [h]
  · intro i _ h
    simp [h]
  · simp

private theorem deriv_cast (g : ℝ → ℝ) :
    deriv (fun s => (g s : ℂ)) = fun s => (↑(deriv g s) : ℂ) := by
  funext s
  by_cases h : DifferentiableAt ℝ g s
  · exact h.hasDerivAt.ofReal_comp.deriv
  · have H : ¬DifferentiableAt ℝ (fun t => (g t : ℂ)) s := by
      intro hc
      exact h (Complex.reCLM.differentiableAt.comp s hc)
    rw [deriv_zero_of_not_differentiableAt H, deriv_zero_of_not_differentiableAt h, ofReal_zero]

theorem jointGenerator_radial (g : ℝ → ℝ) (j : Fin n) (x a : Coord n) :
    jointGenerator (fun y _ => (g (y j) : ℂ)) x a =
      ↑(radialGenerator (n - 1 : ℝ) g (x j)) := by
  rw [jointGenerator_single (fun s => (g s : ℂ)), deriv_cast g,
    deriv_cast (deriv g), radialGenerator]
  push_cast
  ring

theorem JointProblem.tests (h : JointProblem P ℱ Y A) : AreaTests P ℱ Y A where
  modes v := h (mode v) (mode_smooth v)
  powers j k := by
    let g (s : ℝ) := (1 - s) ^ (k + 1)
    have H := h (fun y _ => (g (y j) : ℂ)) (by
      intro p _
      unfold uncurry g
      fun_prop)
    simp_rw [jointGenerator_radial g] at H
    exact LocalTest.of_complex H

/-- Weak convergence for the joint martingale problem on the interior. -/
theorem area_limit_of_joint_problem (hn : 2 ≤ n) {x : Coord n} (hx : ∀ j, 0 < x j)
    (P : ProbabilityMeasure Ω) (p : InteriorPaths P Y A)
    (init : ∀ᵐ ω ∂(P : Measure Ω), Y 0 ω = x ∧ A 0 ω = 0)
    (problem : JointProblem P ℱ Y A) :
    Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) :=
  area_limit_of_martingales hn hx P p init problem.tests

end FlagAreas
