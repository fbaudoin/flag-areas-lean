module

public import FlagAreas.Berger.LiftLaw

/-! A one-dimensional unitary solution has the law of a wrapped Brownian motion. -/

open FlagAreas.Berger FlagAreas.Construction
open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.SkewProduct

variable {n : ℕ}


open ProbabilityTheory

def fixed (_t : ℝ) (_ : Unit) : Row 1 := 1

def point : Measure Unit := Measure.dirac ()

instance : IsProbabilityMeasure point := by unfold point; infer_instance

def trivial : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) where
  seq _ := ⊥
  mono' := monotone_const
  le' _ := bot_le

theorem balance (L : Form 1) (p q : ℕ) :
    source L p q * test L (p-1) (q-1) 1 = ↑(decay 1 0 p q) * test L p q 1 := by
  have E : (Pi.single (0 : Fin 1) (1 : ℂ)) = (1 : Row 1) := by
    funext j
    have := Subsingleton.elim j 0
    simp [this]
  have h : (decay 1 0 p q : ℂ) = 2 * p * q := by
    unfold decay
    push_cast
    ring
  rw [h]
  cases p <;> cases q <;> simp [source,lengthSq,E,test,pow_succ]
  ring

theorem fixed_problem : MomentProblem 0 point trivial fixed := by
  refine ⟨fun _ _ => measurable_const,fun _ _ => Eventually.of_forall fun _ => ?_,?_⟩
  · simp [OnSphere,fixed]
  intro s _ A _ L
  constructor
  · intro i j; unfold Berger.moment fixed; exact continuousOn_const
  intro i j t _
  have E : source L i j * Berger.moment point fixed A L (i-1) (j-1) t =
      ↑(decay 1 0 i j) * Berger.moment point fixed A L i j t := by
    unfold Berger.moment fixed
    rw [← integral_const_mul,← integral_const_mul]
    simp_rw [balance]
  rw [E,sub_self]
  unfold Berger.moment fixed
  exact hasDerivAt_const _ _

def wrapped (B : ℝ≥0 → Noise → ℝ) (x : Noise) (t : ℝ≥0) : Row 1 :=
  fun _ => wave (Real.sqrt 2) (B t x)

variable {Γ : Type*} [m : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Γ → Frame 1}

omit [IsProbabilityMeasure Q] in
theorem one_model (p : ContinuousFrame Q ℱ U) (q : MatrixProblem direction Q ℱ U) :
    Model (Real.sqrt 2) Q ℱ U := by
  have H : flipPath U = U := by
    funext t y
    apply Subtype.ext
    ext i j
    rw [Subsingleton.elim i j]
    rfl
  have e : (basis (Real.sqrt 2) : Directions 1) = direction := by
    funext i j
    rw [Subsingleton.elim i j]
    simp [basis,direction,vertical]
  exact ⟨p,by rw [H,e]; exact q⟩

theorem wrapped_law (p : ContinuousFrame Q ℱ U) (q : MatrixProblem direction Q ℱ U)
    (hi : ∀ᵐ y ∂Q, U 0 y = 1) {B : ℝ≥0 → Noise → ℝ}
    (h : IsBrownianReal B wiener) (hm : ∀ t, Measurable (B t)) :
    wiener.map (wrapped B) = Q.map (tracePath (rowPath U 0)) := by
  have H := fixed_problem.rotated h.toIsPreBrownianReal hm
    (by ring : Real.sqrt 2 ^ 2 = 0^2 + Real.sqrt 2 ^ 2)
  have he : point.map (fixed 0) = Q.map (rowPath U 0 0) := by
    have E : rowPath U 0 0 =ᵐ[Q] fun _ => (1 : Row 1) := by
      filter_upwards [hi] with y hy
      funext j
      rw [Subsingleton.elim j 0]
      simp [rowPath,hy]
    rw [Measure.map_congr E]
    unfold fixed
    simp
  have K := H.law ((one_model p q).diffusion 0).toMoments
    ((rotate_initial h.toIsPreBrownianReal (fixed_problem.meas le_rfl)).trans he)
  have E : tracePath (Berger.rotate fixed B (Real.sqrt 2)) =
      wrapped B ∘ (Prod.snd : Unit × Noise → Noise) := by
    funext z t j
    simp [tracePath,Berger.rotate,fixed,wrapped]
  have mb : Measurable (wrapped B) :=
    Measurable.of_eval fun t => Measurable.of_eval fun _ =>
      (wave_cont _).measurable.comp (hm _)
  rw [E,← Measure.map_map mb measurable_snd,Measure.map_snd_prod,measure_univ,one_smul] at K
  exact K

end FlagAreas.SkewProduct
