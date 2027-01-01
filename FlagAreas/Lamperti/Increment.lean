module

public import FlagAreas.Lamperti.Heat

/-! Removing the phase accumulated before the increment. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Clock
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Lamperti

open FlagAreas.Euclidean
open scoped ComplexConjugate

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}
    {r t s a : ℝ} {z : Row n} {G : Ω → Pinned.Path n}

variable [IsProbabilityMeasure P] {Z : ℝ → Ω → Row n} {A : Set Ω} {L : Form n}

theorem wave_sub (L : Form n) (x y : Row n) :
    wave L (x-y) = wave L (-y) * wave L x := by
  rw [wave,wave,wave,← Complex.exp_add]
  simp only [argF,map_sub,map_neg]
  congr 1
  ring

theorem wave_neg (L : Form n) (x : Row n) : wave L (-x) * wave L x = 1 := by
  rw [← wave_sub,sub_self]
  simp [wave,argF]

omit m in
theorem known_eval (Z : ℝ → Ω → Row n) (hs : 0 ≤ s) : Measurable[known Z s] (Z s) :=
  fun _ he => ⟨_,measurable_pi_apply (⟨s,hs,le_rfl⟩ : Icc 0 s) he,rfl⟩

theorem Heat.increment (h : Heat P Z) (L : Form n) (hs : 0 ≤ s) (hst : s ≤ t)
    (ha : MeasurableSet[known Z s] A) :
    (∫ w in A, wave L (Z t w - Z s w) ∂P) =
      ∫ _ in A, Complex.exp (symbol L * ↑(t-s)) ∂P := by
  let c := Complex.exp (symbol L * ↑(t-s))
  let f (w : Ω) := wave L (-Z s w)
  let g (w : Ω) := wave L (Z t w) - c * wave L (Z s w)
  let F (w : Ω) := wave L (Z t w - Z s w)
  have he (w : Ω) : f w * g w = F w - c := by
    unfold f g F
    rw [wave_sub,mul_sub,mul_left_comm _ c,wave_neg,mul_one]
  have hl := known_le h.meas s
  have hf : Measurable[known Z s] f := by
    let _ := known Z s
    exact (wave_cont L).measurable.comp (known_eval Z hs).neg
  have hg : Integrable g P := (h.int L t).sub ((h.int L s).const_mul c)
  have hi : Integrable F P :=
    (integrable_const 1).mono' ((wave_cont L).measurable.comp
      ((h.meas t).sub (h.meas s))).aestronglyMeasurable (.of_forall fun _ => (wave_norm L _).le)
  have hp : Integrable (fun w => f w * g w) P := by
    simp_rw [he]
    exact hi.sub (integrable_const _)
  have hz : (fun _ => (0 : ℂ)) =ᵐ[P] P[g | known Z s] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hl hg
      (fun _ _ _ => (integrable_const _).integrableOn) ?_ stronglyMeasurable_const.aestronglyMeasurable
    intro E hE _
    unfold g
    rw [integral_sub (h.int L t).restrict ((h.int L s).const_mul c).restrict,
      integral_const_mul,h.evolve L hs hst hE,sub_self,integral_zero]
  have H := condExp_bilin_of_stronglyMeasurable_left
    (ContinuousLinearMap.mul ℝ ℂ) hf.stronglyMeasurable (g := g) hp hg
  have hc : ∫ w in A, f w * g w ∂P = 0 := by
    rw [← setIntegral_condExp hl hp ha]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae H,ae_restrict_of_ae hz] with w hw hw'
    exact hw.trans (show f w * P[g | known Z s] w = 0 by rw [← hw',mul_zero])
  simp_rw [he] at hc
  rw [integral_sub hi.restrict (integrable_const _)] at hc
  exact sub_eq_zero.mp hc

end FlagAreas.Lamperti
