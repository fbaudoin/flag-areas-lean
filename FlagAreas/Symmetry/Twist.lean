module

public import FlagAreas.Symmetry.Haar

/-! Rotating all observations of a matrix solution by a fixed torus element. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Construction
open scoped NNReal Matrix.Norms.Operator BigOperators

@[expose] public noncomputable section

namespace FlagAreas.Symmetry

variable {n : ℕ} {D : Directions n} {F : Mat n → ℂ}
open FlagAreas.Uniqueness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n}
    {s t : ℝ} {A : Set Ω}

def twist (U : ℝ → Ω → Frame n) (z : Torus n) (t : ℝ) (x : Ω) :=
  U t x * phaseMatrix z

theorem twist_frame (p : ContinuousFrame P ℱ U) (z : Torus n) :
    ContinuousFrame P ℱ (twist U z) := by
  constructor
  · intro t i j
    simp only [twist,rotate_entry]
    exact (p.entry t i j).mul_const _
  · intro t ht i j
    simp only [twist,rotate_entry]
    exact (p.negative t ht i j).mul_const _
  · exact p.paths.mono fun x hx => hx.mul continuousOn_const

theorem twist_problem (hd : D = direction ∨ D = horizontalDir)
    (hp : MatrixProblem D P ℱ U) (z : Torus n) :
    MatrixProblem D P ℱ (twist U z) := by
  intro F hF
  apply (hp _ (translate_smooth hF (phaseMatrix z))).congr
  refine ae_of_all _ fun x t _ => ⟨rfl,?_⟩
  rcases hd with rfl | rfl
  · exact full_translate hF _ _
  · exact horizontal_translate hF _ _

variable [IsProbabilityMeasure P]

theorem twist_cont (p : ContinuousFrame P ℱ U) (ht : 0 ≤ t) (hF : Continuous F)
    (L : ℂ →L[ℝ] ℝ) :
    Continuous (fun z => ∫ x in A, L (F (twist U z t x)) ∂P) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (show Continuous (fun V : Frame n => L (F V)) from
      L.continuous.comp (hF.comp continuous_subtypeVal)).continuousOn
  refine continuous_of_dominated (bound := fun _ => C)
    (fun z => (L.continuous.measurable.comp
      ((twist_frame p z).eval t ht hF)).aestronglyMeasurable)
    (fun z => ae_of_all _ fun x => hC (twist U z t x) (mem_univ _))
    (integrable_const _) (ae_of_all _ fun x => ?_)
  exact L.continuous.comp (hF.comp (continuous_subtypeVal.comp
    (continuous_const.mul phase_continuous)))

def smear (P : Measure Ω) (U : ℝ → Ω → Frame n) (A : Set Ω)
    (s : ℝ) (F : Mat n → ℂ) (L : ℂ →L[ℝ] ℝ) (t : ℝ) (W : Frame n) :=
  ∫ z, shifted P (twist U z) A s F L t W ∂haar n

theorem twist_bound (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω)
    (hF : Continuous F) (L : ℂ →L[ℝ] ℝ) :
    ∃ C : ℝ, ∀ Y : Ω → Frame n, ‖∫ x in A, L (F (Y x)) ∂P‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (show Continuous (fun V : Frame n => L (F V)) from
      L.continuous.comp (hF.comp continuous_subtypeVal)).continuousOn
  refine ⟨C * (P.restrict A).real univ, fun Y => ?_⟩
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => hC (Y x) (mem_univ _))

theorem smear_cont (p : ContinuousFrame P ℱ U) (hs : 0 ≤ s)
    (hF : ContDiff ℝ 2 F) (L : ℂ →L[ℝ] ℝ) :
    ContinuousOn (Function.uncurry (smear P U A s F L)) (Ici 0 ×ˢ univ) := by
  have hfc (E : Type) [MetricSpace E] : FirstCountableTopology E := inferInstance
  have : FirstCountableTopology (Frame n) := hfc (Frame n)
  obtain ⟨C,hC⟩ := twist_bound P A hF.continuous L
  refine continuousOn_of_dominated (μ := haar n) (bound := fun _ => C)
    (F := fun u : ℝ × Frame n => fun z => shifted P (twist U z) A s F L u.1 u.2)
    (fun u hu => ?_) (fun u _ => ae_of_all _ fun z => ?_)
    (integrable_const _) (ae_of_all _ fun z => shifted_cont (twist_frame p z) hs hF L)
  · exact (twist_cont (A := A) p (add_nonneg hu.1 hs)
      (translate_smooth hF u.2).continuous L).aestronglyMeasurable
  · exact hC (fun x => twist U z (u.1+s) x * u.2)

theorem smear_invariant (P : Measure Ω) (U : ℝ → Ω → Frame n) (A : Set Ω)
    (s : ℝ) (F : Mat n → ℂ) (L : ℂ →L[ℝ] ℝ) (t : ℝ) (W : Frame n) (k : ℕ) (d : Choice n) :
    smear P U A s F L t (leftJump direction_skew k W d) =
      smear P U A s F L t (leftJump horizontalDir_skew k W d) := by
  have he (V : Frame n) (z : Torus n) :
      shifted P (twist U z) A s F L t V = shifted P U A s F L t (phaseMatrix z * V) := by
    unfold shifted
    congr 1
    funext x
    exact congrArg (fun M : Frame n => L (F M)) (mul_assoc (U (t+s) x) (phaseMatrix z) V)
  simp only [smear, he]
  exact phase_average W k d

end FlagAreas.Symmetry
