module

public import FlagAreas.Angular

/-! Simultaneous winding limits at the level of the joint generator (§5). -/

open Filter Topology MeasureTheory Set Complex
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {n : ℕ}
    {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n} {B : Angular n}
    {x : Coord n} {a : State n}

theorem AngularProblem.interior (problem : AngularProblem B P ℱ Y A)
    (hn : 2 ≤ n) (hx : ∀ j, 0 < x j)
    (init : ∀ᵐ ω ∂P, Y 0 ω = x) (p : ClosedPaths P Y A) :
    InteriorPaths P Y A := by
  have hd : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have pos (j : Fin n) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → 0 < Y t ω j := by
    refine radial_nonexit (ℱ := ℱ) (Y := fun t ω => Y t ω j) hd (hx j)
      (init.mono fun ω h => congrFun h j)
      (p.paths.mono fun ω h => ⟨h.1 j, fun t ht => h.2.2 t ht j⟩) ?_
    intro δ hδ
    exact problem.radial j _ fun s hs =>
      ((show ContDiffAt ℝ 2 (fun t => δ + t) s by fun_prop).log (add_pos hδ hs).ne').neg
  refine ⟨p.radial, p.angle, ?_⟩
  filter_upwards [p.paths, ae_all_iff.mpr pos] with ω h hpos
  exact ⟨h.1, h.2.1, fun t ht j => ⟨hpos j t ht, (h.2.2 t ht j).2⟩⟩

theorem AngularProblem.weighted (problem : AngularProblem B P ℱ Y A)
    (p : InteriorPaths P Y A) (hx : ∀ j, 0 < x j)
    (init : ∀ᵐ ω ∂P, Y 0 ω = x ∧ A 0 ω = a) (u : State n) (t : ℝ) (ht : 0 < t) :
    (∫ ω, (terminalWeight u t (Y t ω) : ℂ) *
      cexp (↑(inner ℝ (t⁻¹ • A t ω) u) * I) ∂P) =
      (weightedRhs x u t : ℂ) * cexp (↑(inner ℝ (t⁻¹ • a) u) * I) *
        ↑(Real.exp (-quadratic B u / t)) := by
  let v : Coord n := fun j => u j / t
  have eig := angular_mode B v
  have H := eigen_expectation init
    (fun s hs => p.paths.mono fun ω h j => (h.2.2 s hs j).1)
    v _ _ eig ((problem _ (mode_smooth v)).dynkin (p.eigen_test v _ _ eig)) t ht
  have E : -(rate v + quadratic B v) * t =
      (-((n : ℝ) - 1) * (∑ j, |u j|) - crossTerm u / 2 / t) + -quadratic B u / t := by
    rw [neg_add, add_mul, ← scaling u ht]
    unfold v
    rw [quadratic_scale]
    field_simp
  calc
    _ = ∫ ω, mode v (Y t ω) (A t ω) ∂P :=
      integral_congr_ae (p.paths.mono fun ω h =>
        (mode_scaled u _ _ (fun j => (h.2.2 t ht.le j).1) ht).symm)
    _ = _ := by
      rw [H, E, Real.exp_add, ofReal_mul, weightedRhs, ofReal_mul]
      unfold v
      rw [mode_scaled u a x hx ht]
      ring

/-- Any fixed angular second-order correction contributes an exponent of
order 1/t. No sign assumption on the correction is used. -/
theorem angular_limit (hn : 2 ≤ n) (hx : ∀ j, 0 < x j)
    (P : ProbabilityMeasure Ω) (p : ClosedPaths P Y A)
    (init : ∀ᵐ ω ∂(P : Measure Ω), Y 0 ω = x ∧ A 0 ω = a)
    (problem : AngularProblem B P ℱ Y A) :
    Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  have hp := problem.interior hn hx (init.mono fun _ h => h.1) p
  have box : ∀ t, 0 < t → ∀ᵐ ω ∂(P : Measure Ω), ∀ j, Y t ω j ∈ Icc (0 : ℝ) 1 :=
    fun t ht => p.paths.mono fun ω h => h.2.2 t ht.le
  have hd : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n from hn))
  have avoid : AvoidsBoundary P Y := by
    refine avoidsBoundary_of_moments p.radial box hd fun j =>
      moments_of_generator p.radial box j ?_
    intro k t ht
    have H := problem.radial j (fun s => (1 - s) ^ (k + 1)) (by intros; fun_prop)
    exact ((H.dynkin (hp.power_test _ j k) t ht.le).hasDerivAt (Ici_mem_nhds ht))
  refine tendsto_limitLaw_of_weighted_tendsto hn P (fun t ω => t⁻¹ • A t ω) Y
    (fun t => (p.angle t).const_smul (t⁻¹ : ℝ)) p.radial box avoid fun u => ?_
  have h₁ := Complex.continuous_ofReal.continuousAt.tendsto.comp (weightedRhs_tendsto hx u)
  have h₂ : Tendsto (fun t : ℝ => cexp (↑(inner ℝ (t⁻¹ • a) u) * I)) atTop (𝓝 1) := by
    have H : Tendsto (fun t : ℝ => t⁻¹ • a) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const a
    have K : Tendsto (fun t : ℝ => inner ℝ (t⁻¹ • a) u) atTop (𝓝 (inner ℝ (0 : State n) u)) := H.inner tendsto_const_nhds
    simpa using (K.ofReal.mul_const I).cexp
  have h₃ : Tendsto (fun t : ℝ => (Real.exp (-quadratic B u / t) : ℂ)) atTop (𝓝 1) := by
    have h : Tendsto (fun t : ℝ => -quadratic B u / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [Real.exp_zero, ofReal_one] using h.rexp.ofReal
  have H := (h₁.mul h₂).mul h₃
  rw [mul_one, mul_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (problem.weighted hp hx init u t ht).symm

/-- §5 at the generator level, including the round case μ = 1. -/
theorem winding_limit (μ : ℝ) (hn : 2 ≤ n) (hx : ∀ j, 0 < x j)
    (P : ProbabilityMeasure Ω) (p : ClosedPaths P Y A)
    (init : ∀ᵐ ω ∂(P : Measure Ω), Y 0 ω = x ∧ A 0 ω = a)
    (problem : AngularProblem (berger μ) P ℱ Y A) :
    Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) :=
  angular_limit hn hx P p init problem

end FlagAreas
