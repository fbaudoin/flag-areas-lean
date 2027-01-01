module

public import FlagAreas.Symmetry.Evolution
public import FlagAreas.Uniqueness.Cylinder
public import FlagAreas.Projection

/-! Marginal laws after independent uniform column phases. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Construction
open scoped NNReal Matrix.Norms.Operator BigOperators

@[expose] public noncomputable section

namespace FlagAreas.Symmetry

variable {n : ℕ} {D : Directions n} {F : Mat n → ℂ}
open FlagAreas.Uniqueness

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n}
    {s t : ℝ} {A : Set Ω}

def randomized (U : ℝ → Ω → Frame n) (t : ℝ) (w : Torus n × Ω) := twist U w.1 t w.2

theorem random_meas (p : ContinuousFrame P ℱ U) (ht : 0 ≤ t) :
    Measurable (readFrame (randomized U) t) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have h := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (read_meas p ht))
  have hz : Continuous (fun z : Torus n => (z j : ℂ)) :=
    continuous_subtypeVal.comp (continuous_apply j)
  simp only [randomized,twist,rotate_entry,readFrame]
  exact (h.comp measurable_snd).mul (hz.measurable.comp measurable_fst)

variable [IsProbabilityMeasure P]

theorem random_int (p : ContinuousFrame P ℱ U) (ht : 0 ≤ t) (hF : Continuous F) :
    Integrable (fun w => F (randomized U t w)) ((haar n).prod P) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (show Continuous (fun V : Frame n => F V) from hF.comp continuous_subtypeVal).continuousOn
  have hm : Continuous (fun z : Entries n => F (Matrix.of z)) :=
    hF.comp (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i))
  exact Integrable.of_bound (hm.measurable.comp (random_meas p ht)).aestronglyMeasurable C
    (ae_of_all _ fun w => hC (randomized U t w) (mem_univ _))

theorem smear_eq (p : ContinuousFrame P ℱ U) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hF : ContDiff ℝ 2 F) (L : ℂ →L[ℝ] ℝ) (W : Frame n) :
    smear P U A s F L t W =
      L (∫ w in univ ×ˢ A, translate F W (randomized U (t+s) w) ∂(haar n).prod P) := by
  have hi := random_int p (add_nonneg ht hs) (translate_smooth hF W).continuous
  rw [← L.integral_comp_comm hi.integrableOn]
  have h : IntegrableOn (fun w => L (translate F W (randomized U (t+s) w)))
      (univ ×ˢ A) ((haar n).prod P) := (L.integrable_comp hi).integrableOn
  unfold IntegrableOn at h
  rw [← Measure.prod_restrict,Measure.restrict_univ] at h ⊢
  exact (integral_prod _ h).symm

variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {ℱ' : Filtration ℝ≥0 m'} {V : ℝ → Ω' → Frame n}
    {B : Set Ω'} {D' : Directions n}

def OrbitAgree (P : Measure Ω) (U : ℝ → Ω → Frame n) (A : Set Ω)
    (Q : Measure Ω') (V : ℝ → Ω' → Frame n) (B : Set Ω') (s : ℝ) :=
  Agree ((haar n).prod P) (randomized U) (univ ×ˢ A)
    ((haar n).prod Q) (randomized V) (univ ×ˢ B) s

theorem OrbitAgree.propagate [NeZero n] (h : OrbitAgree P U A Q V B s)
    (hd : D = direction ∨ D = horizontalDir) (hd' : D' = direction ∨ D' = horizontalDir)
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (q : ContinuousFrame Q ℱ' V) (hq : MatrixProblem D' Q ℱ' V)
    (hs : 0 ≤ s) (hst : s ≤ t)
    (hA : MeasurableSet[ℱ s.toNNReal] A) (hB : MeasurableSet[ℱ' s.toNNReal] B) :
    OrbitAgree P U A Q V B t := by
  intro F hF
  have H (L : ℂ →L[ℝ] ℝ) :
      L (∫ x in univ ×ˢ A, F (randomized U t x) ∂(haar n).prod P) =
      L (∫ y in univ ×ˢ B, F (randomized V t y) ∂(haar n).prod Q) := by
    have hu := smear_evolution hd p hp hs hA hF L
    have hv := smear_evolution hd' q hq hs hB hF L
    have he (W : Frame n) : smear P U A s F L 0 W = smear Q V B s F L 0 W := by
      rw [smear_eq p hs le_rfl hF, smear_eq q hs le_rfl hF, zero_add,
        h _ (translate_smooth hF W)]
    have ht := sub_nonneg.mpr hst
    have eq := le_antisymm (hu.compare hv (fun W => (he W).le) ht 1)
      (hv.compare hu (fun W => (he W).ge) ht 1)
    rw [smear_eq p hs ht hF, smear_eq q hs ht hF] at eq
    simpa [translate] using eq
  exact Complex.ext (H Complex.reCLM) (H Complex.imCLM)

end FlagAreas.Symmetry
