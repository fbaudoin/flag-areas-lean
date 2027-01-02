module

public import FlagAreas.Manuscript.Area
public import FlagAreas.Bundle.Integral
public import FlagAreas.Variation.Motion

/-! Sections 4.1–4.2 and 4.4. The connection is Bundle.connection. -/

open Filter Topology MeasureTheory Set ProbabilityTheory FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Manuscript

open FlagAreas.Affine

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin (n+1)}
    {X : ℝ → Ω → FullFlag (n+1)} {A : ℝ → Ω → State (n+1)}
    {W : FullFlag (n+1)} {z : Coord (n+1)}

/-- Line 794. The displayed matrix is a horizontal Brownian lift.
Every component of its integrated connection vanishes. -/
theorem WithArea.horizontal_lift (h : WithArea P ℱ r X A) (hn : 0 < n) :
    ∃ U : ℝ → Ω → Frame (n+1), ContinuousFrame P ℱ U ∧ MatrixProblem horizontalDir P ℱ U ∧
      (∀ T, 0 ≤ T → ∀ (M : Mesh T) j,
        TendstoInMeasure P (meshSum (Bundle.step (1/2) j) U M) atTop (fun _ => 0)) ∧
      ∀ᵐ ω ∂P, A 0 ω = 0 ∧ ∀ t, 0 ≤ t → projection U t ω = X t ω ∧
        ∀ j, let w := small r (X t ω)
             let b := Complex.exp (↑(A t ω j) * Complex.I) / ↑(Real.sqrt (1 + radius w j))
             U t ω r j = b ∧ ∀ i, U t ω (r.succAbove i) j = b * w (i,j) := by
  obtain ⟨U,p,q,e⟩ := Joint.small_lift hn h.diffusion h.initial (h.ito hn) h.continuous
  exact ⟨U,p,q,fun _ ht M => Bundle.horizontal_integral p q ht M (1/2),e⟩

/-- Line 829. The joint generator acts on C² functions of the n free
rows and the n+1 angles, with no support restriction. -/
theorem WithArea.joint_generator (h : WithArea P ℱ r X A) (hn : 0 < n)
    (F : Joint.SmallSpace n → ℂ) (hf : ContDiff ℝ 2 F) :
    GeneratorTest P ℱ (fun t ω => F (small r (X t ω),A t ω))
      (fun t ω => Joint.smallGenerator F (small r (X t ω)) (A t ω)) :=
  Joint.random_test hn h.diffusion h.initial (h.ito hn) h.continuous h.adapted F hf

def sigma (Y : ℝ → Ω → Coord n) (T : ℝ) (ω : Ω) (i j : Fin n) :=
  if i = j then ∫ s in (0:ℝ)..T, (1 - Y s ω i) / Y s ω i else T

/-- Line 872. At each positive time the conditional Gaussian covariance
has the given entries and is positive definite almost surely. -/
theorem WithArea.radial_area (h : WithArea P ℱ r X A) (hn : 0 < n) :
    let Y := flagWeights X r
    (∀ f : Coord (n+1) → Coord (n+1) → ℂ,
      (∀ z, z ∈ Gaussian.orthant (n+1) → ContDiffAt ℝ 2 (Function.uncurry f) z) →
      GeneratorTest P ℱ (fun t ω => f (Y t ω) (A t ω))
        (fun t ω => jointGenerator f (Y t ω) (A t ω))) ∧
    ∀ T : ℝ≥0, 0 < T → ∀ᵐ ω ∂P,
      Gaussian.Centered (Gaussian.kernel P Y A T ω) (sigma Y T ω) ∧
      Variation.Definite (sigma Y T ω) := by
  have c := (Immersion.gaussian_area (by omega) h.diffusion h.initial (h.ito hn)
    h.continuous (fun t => (h.adapted t).mono (ℱ.le t) le_rfl)).2.1
  refine ⟨Gaussian.random_test hn h.diffusion h.initial (h.ito hn) h.continuous,fun T ht => ?_⟩
  have E : Gaussian.covariance 0 (flagWeights X r) T = sigma (flagWeights X r) T :=
    funext fun ω => funext fun i => funext (Gaussian.horizontal_covariance _ _ ω i)
  filter_upwards [c T,Variation.flag_definite (by omega) h.diffusion h.initial] with ω hω hd
  rw [← E]
  have z0 : Gaussian.covariance 0 (flagWeights X r) 0 ω = 0 := by
    funext i j
    simp [Gaussian.covariance]
  exact ⟨hω,by simpa only [z0,sub_zero] using hd 0 T le_rfl (NNReal.coe_pos.mpr ht)⟩

/-- On Euclidean space the coordinate random variables are independent,
each with the characteristic function stated in §4.4. -/
def IndependentCauchy (μ : ProbabilityMeasure (State (n+1))) : Prop :=
  iIndepFun (fun j : Fin (n+1) => fun x : State (n+1) => x j) (μ : Measure _) ∧
    ∀ j : Fin (n+1), let ν := (μ : Measure (State (n+1))).map (fun x => x j)
         ν = cauchyMeasure 0 n ∧ ∀ v, charFun ν v = ↑(Real.exp (-(n:ℝ) * |v|))

theorem cauchy (n : ℕ) : IndependentCauchy (limitLaw (n+1)) := by
  refine ⟨cauchy_independent _,fun j => ?_⟩
  dsimp only
  rw [cauchy_marginal]
  exact ⟨rfl,fun v => by simp [charFun_cauchy_zero]⟩

/-- Line 1029. The initial flag may be random. -/
theorem area_limit (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r) (s : AreaLimit P r X A (1/2)) :
    Tendsto (fun t : ℝ => P.toProbabilityMeasure.map (fun ω => t⁻¹ • A t ω))
      atTop (𝓝 (limitLaw (n+1))) ∧ IndependentCauchy (limitLaw (n+1)) :=
  ⟨((area_iff hn p hi _).mp s).cauchy (by omega) p hi,cauchy n⟩

end FlagAreas.Manuscript
