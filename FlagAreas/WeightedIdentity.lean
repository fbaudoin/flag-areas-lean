module

public import FlagAreas.Eigenfunction
public import FlagAreas.Moments

/-! Recover the weighted identity from the joint generator's expectation equation. -/

open Filter Topology MeasureTheory Set Complex

@[expose] public noncomputable section

namespace FlagAreas

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private theorem solve_decay (f : ℝ → ℂ) (b : ℝ)
    (h : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt f (f s * ↑(-b)) (Ici 0) s)
    (t : ℝ) (ht : 0 < t) : f t = f 0 * ↑(Real.exp (-b * t)) := by
  let F (s : ℝ) := f s * ↑(Real.exp (b * s))
  have D : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt F ((fun _ => (0 : ℂ)) s) (Ici 0) s := by
    intro s hs
    have H := (((hasDerivAt_id' s).const_mul b).exp.ofReal_comp)
    convert (h s hs).mul H.hasDerivWithinAt using 1
    push_cast
    ring
  have E := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le D
    (C := 0) (by simp) (show t ∈ Ici 0 from ht.le) (mem_Ici.mpr le_rfl)
  have he : F t = F 0 := by symm; simpa [sub_eq_zero] using E
  simp only [F, mul_zero, Real.exp_zero, ofReal_one, mul_one] at he
  rw [← he, mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_mul, add_neg_cancel,
    Real.exp_zero, ofReal_one, mul_one]

/-- Differential Dynkin identity on the joint Fourier modes. Time zero
uses a right derivative. The angle process A here is unscaled. -/
def ModeEquation (P : Measure Ω) (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) : Prop :=
  ∀ (v : Coord n) (s : ℝ), 0 ≤ s →
    HasDerivWithinAt (fun r => ∫ ω, mode v (Y r ω) (A r ω) ∂P)
      (∫ ω, jointGenerator (mode v) (Y s ω) (A s ω) ∂P) (Ici 0) s

/-- Expectation of an eigenmode with deterministic starting angle. -/
theorem eigen_expectation {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n} {x : Coord n} {a : State n}
    (init : ∀ᵐ ω ∂P, Y 0 ω = x ∧ A 0 ω = a)
    (pos : ∀ s, 0 ≤ s → ∀ᵐ ω ∂P, ∀ j, 0 < Y s ω j)
    (v : Coord n) (G : Coord n → Coord n → ℂ) (b : ℝ)
    (eig : ∀ y z, (∀ j, 0 < y j) → G y z = mode v y z * ↑(-b))
    (eqn : ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt (fun r => ∫ ω, mode v (Y r ω) (A r ω) ∂P)
        (∫ ω, G (Y s ω) (A s ω) ∂P) (Ici 0) s)
    (t : ℝ) (ht : 0 < t) :
    (∫ ω, mode v (Y t ω) (A t ω) ∂P) = mode v x a * ↑(Real.exp (-b * t)) := by
  let f (s : ℝ) := ∫ ω, mode v (Y s ω) (A s ω) ∂P
  have D (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt f (f s * ↑(-b)) (Ici 0) s := by
    have h := eqn s hs
    have he : (∫ ω, G (Y s ω) (A s ω) ∂P) = f s * ↑(-b) := by
      unfold f
      rw [← integral_mul_const]
      exact integral_congr_ae ((pos s hs).mono fun ω hω => eig _ _ hω)
    rwa [he] at h
  have H : f 0 = mode v x a := by
    unfold f
    calc
      _ = ∫ _ω, mode v x a ∂P := by
        apply integral_congr_ae
        filter_upwards [init] with ω h
        simp [h.1, h.2]
      _ = _ := by simp
  exact (solve_decay f (b) D t ht).trans (by rw [H])

theorem mode_expectation {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n} {x : Coord n}
    (init : ∀ᵐ ω ∂P, Y 0 ω = x ∧ A 0 ω = 0)
    (pos : ∀ s, 0 ≤ s → ∀ᵐ ω ∂P, ∀ j, 0 < Y s ω j)
    (eqn : ModeEquation P Y A) (v : Coord n) (t : ℝ) (ht : 0 < t) :
    (∫ ω, mode v (Y t ω) (A t ω) ∂P) = mode v x 0 * ↑(Real.exp (-rate v * t)) := by
  exact eigen_expectation init pos v _ _ (jointGenerator_mode v) (eqn v) t ht

theorem scaling (u : Coord n) {t : ℝ} (ht : 0 < t) :
    -rate (fun j => u j / t) * t =
      -((n : ℝ) - 1) * (∑ j, |u j|) - crossTerm u / 2 / t := by
  have h : crossTerm (fun j => u j / t) = crossTerm u / (t * t) := by
    unfold crossTerm
    simp_rw [Finset.sum_div, div_mul_div_comm, abs_div, abs_of_pos (mul_pos ht ht), add_div]
  rw [rate, h]
  simp_rw [abs_div, abs_of_pos ht, ← Finset.sum_div]
  field_simp
  ring

theorem mode_scaled (u a : State n) (x : Coord n) (hx : ∀ j, 0 < x j)
    {t : ℝ} (ht : 0 < t) :
    mode (fun j => u j / t) x a = (terminalWeight u t x : ℂ) *
      cexp (↑(inner ℝ (t⁻¹ • a) u) * I) := by
  rw [mode_eq _ _ _ hx, PiLp.inner_apply]
  have H (j : Fin n) : |u j / t| / 2 = |u j| / 2 / t := by
    rw [abs_div, abs_of_pos ht]; ring
  simp only [terminalWeight, H, Real.inner_apply, PiLp.smul_apply, smul_eq_mul]
  congr 4
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Integrated formula in §4.4. The frequency is fixed while solving
the expectation equation, then set to u/t at the terminal time. -/
theorem weighted_identity {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n} {x : Coord n}
    (hx : ∀ j, 0 < x j) (init : ∀ᵐ ω ∂P, Y 0 ω = x ∧ A 0 ω = 0)
    (pos : ∀ s, 0 ≤ s → ∀ᵐ ω ∂P, ∀ j, 0 < Y s ω j)
    (eqn : ModeEquation P Y A) (u : State n) (t : ℝ) (ht : 0 < t) :
    (∫ ω, (terminalWeight u t (Y t ω) : ℂ) *
      cexp (↑(inner ℝ (t⁻¹ • A t ω) u) * I) ∂P) = (weightedRhs x u t : ℂ) := by
  have H := mode_expectation init pos eqn (fun j => u j / t) t ht
  rw [scaling u ht] at H
  have zero := mode_scaled u 0 x hx ht
  simp only [smul_zero, inner_zero_left, ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at zero
  calc
    _ = ∫ ω, mode (fun j => u j / t) (Y t ω) (A t ω) ∂P :=
      integral_congr_ae ((pos t ht.le).mono fun ω h => (mode_scaled u _ _ h ht).symm)
    _ = _ := by
      rw [H, weightedRhs, ofReal_mul, mul_comm]
      rw [show (0 : Coord n) = ⇑(0 : State n) by rfl, zero]

/-- Joint area limit under the two generator expectation equations.
The conclusion uses the laws of the actual rescalings of A. -/
theorem area_limit_of_equations (hn : 2 ≤ n) {x : Coord n} (hx : ∀ j, 0 < x j)
    (P : ProbabilityMeasure Ω) (A : ℝ → Ω → State n) (Y : ℝ → Ω → Coord n)
    (hA : ∀ t, Measurable (A t)) (hY : ∀ t j, Measurable fun ω => Y t ω j)
    (init : ∀ᵐ ω ∂(P : Measure Ω), Y 0 ω = x ∧ A 0 ω = 0)
    (box : ∀ t, 0 ≤ t → ∀ᵐ ω ∂(P : Measure Ω), ∀ j, Y t ω j ∈ Ioc (0 : ℝ) 1)
    (dynkin : ∀ j (k : ℕ) (t : ℝ), 0 < t → HasDerivAt (radialMoment P Y j (k + 1))
      (∫ ω, radialGenerator (n - 1 : ℝ) (fun y => (1 - y) ^ (k + 1)) (Y t ω j) ∂(P : Measure Ω)) t)
    (eqn : ModeEquation P Y A) :
    Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  refine tendsto_limitLaw_of_generator hn hx P (fun t ω => t⁻¹ • A t ω) Y
    (fun t => by fun_prop) hY ?_ dynkin (weighted_identity hx init ?_ eqn)
  · exact fun t ht => (box t ht.le).mono fun ω h j => ⟨(h j).1.le, (h j).2⟩
  · exact fun t ht => (box t ht).mono fun ω h j => (h j).1

end FlagAreas
