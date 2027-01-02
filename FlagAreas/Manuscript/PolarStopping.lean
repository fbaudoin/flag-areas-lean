module

public import FlagAreas.Manuscript.Flow
public import FlagAreas.Manuscript.Joint
public import FlagAreas.Manuscript.Markov

public import FlagAreas.Spherical.Section

/-! The pivot row suffices for the strong Markov property of masses and areas. -/

open Filter Topology MeasureTheory Set ProbabilityTheory FlagAreas.Geometry FlagAreas.Area
open FlagAreas.Normal FlagAreas.Affine
open scoped NNReal Matrix.Norms.Operator FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Manuscript

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin (n+1)}
    {X : ℝ → Ω → FullFlag (n+1)} {A : ℝ → Ω → State (n+1)}

open JacobiProcess

def polarView (r : Fin (n+1)) (z : Lifted (n+1)) : PolarState n :=
  (massPoint r (flag z.1),z.2)

theorem polarView_meas (r : Fin (n+1)) : Measurable (polarView r) :=
  ((mass_cont r).measurable.comp ((flag_continuous _).measurable.comp measurable_fst)).prodMk
    measurable_snd

def polarRow (z : PolarState n) : Row (n+1) :=
  fun i => ↑(Real.sqrt (z.1.val i)) * Complex.exp (↑(z.2 i) * Complex.I)

def polarFrame (r : Fin (n+1)) (z : PolarState n) : Lifted (n+1) :=
  (Berger.flipFrame (Spherical.sectionFrame r (polarRow z)),z.2)

theorem polarFrame_meas (r : Fin (n+1)) : Measurable (polarFrame r) := by
  have hm : Measurable (polarRow (n := n)) := by
    apply Continuous.measurable
    apply continuous_pi
    intro i
    have h₁ : Continuous (fun z : PolarState n => z.1.val i) :=
      (continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)
    have h₂ : Continuous (fun z : PolarState n => z.2 i) :=
      (PiLp.continuous_apply 2 _ i).comp continuous_snd
    exact (Complex.continuous_ofReal.comp h₁.sqrt).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h₂).mul continuous_const))
  refine Measurable.prodMk ?_ measurable_snd
  apply (entry_embedding _).measurable_comp_iff.mp
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp
    ((entry_embedding _).measurable.comp ((Spherical.section_meas r).comp hm)))

theorem polar_flow {U V : Frame (n+1)} (e : U r = V r) (a : State (n+1))
    (t : ℝ≥0) (w : Strong.Trajectory (n+1)) :
    polarView r (flow r t ((U,a),w)) = polarView r (flow r t ((V,a),w)) := by
  have H (s : ℝ≥0) : move (U,a) w s r = move (V,a) w s r := by
    funext j
    change ((U : Mat (n+1)) * (w.1 s : Mat (n+1))) r j = ((V : Mat (n+1)) * (w.1 s : Mat (n+1))) r j
    simp only [Matrix.mul_apply,e]
  refine Prod.ext (Subtype.ext ?_) ?_
  · change (flag (move (U,a) w t)).weights r = (flag (move (V,a) w t)).weights r
    rw [flag_weights,flag_weights]
    funext j
    simp only [weights,H]
  · simp only [polarView,flow,H]

theorem WithArea.strong_polar (h : WithArea P ℱ r X A) (hn : 0 < n) :
    ∃ K : ℝ≥0 → Kernel (PolarState n) (PolarState n),
      (∀ t, IsMarkovKernel (K t)) ∧ StrongTransition P ℱ (polarPath r X A) K := by
  obtain ⟨a,p⟩ := Immersion.reconstruct (by omega) h.diffusion h.initial
  have he := p.identify h.diffusion (h.diffusion.random_affine h.initial) (h.ito hn) h.continuous
  have hi := p.projection.mono fun _ hw t ht => (hw t ht).1
  apply projected_transition p.cont p.problem hi he h.adapted h.continuous
    (polarView_meas r) (polarFrame_meas r)
  filter_upwards [p.projection,he,p.wind_eq h.diffusion,h.diffusion.random_nonexit h.initial]
    with ω hp e ew hw s hs
  refine ⟨congrArg (fun W => (massPoint r W,A s ω)) (hp s hs).2.1,fun t w => ?_⟩
  apply polar_flow
  have E : polarRow (polarPath r X A s ω) = Immersion.recovered a r X s ω r := by
    funext j
    change ↑(Real.sqrt ((X s ω).weights r j)) * Complex.exp (↑(A s ω j) * Complex.I) = _
    rw [← (hp s hs).2.1,Geometry.projection,flag_weights,weights,Real.sqrt_sq (norm_nonneg _)]
    simp only [e s hs,ew s hs,Immersion.recovered_eq a r X hs,Affine.lift,max_eq_left hs]
    exact Immersion.pivot_phase (hw s hs) _ j
  simp only [E]
  exact Spherical.section_spec r (weights_sum _ r)

end FlagAreas.Manuscript
