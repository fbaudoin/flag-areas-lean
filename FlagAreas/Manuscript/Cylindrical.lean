module

public import FlagAreas.Manuscript.PolarStopping
public import FlagAreas.Manuscript.Joint
public import FlagAreas.Manuscript.Markov

/-! The two joint processes of §4.2 with transition laws. -/

open Filter Topology MeasureTheory Set ProbabilityTheory FlagAreas.Geometry FlagAreas.Area
open FlagAreas.Normal FlagAreas.Affine
open scoped NNReal Matrix.Norms.Operator FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Manuscript

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin (n+1)}
    {X : ℝ → Ω → FullFlag (n+1)} {A : ℝ → Ω → State (n+1)}

def restoreRow (r : Fin (n+1)) (z : Chart n) : AffineSpace (n+1) :=
  fun p => Fin.insertNth (α := fun _ => ℂ) r 1 (fun i => z (i,p.2)) p.1

theorem restore_small {W : FullFlag (n+1)} (hw : W ∈ interior r) :
    restoreRow r (small r W) = coord r W := by
  funext p
  have H : Fin.insertNth (α := fun _ => ℂ) r 1 (fun i => small r W (i,p.2)) =
      fun i => coord r W (i,p.2) :=
    Fin.insertNth_eq_iff.mpr ⟨(pivot_one hw _).symm,rfl⟩
  exact congrFun H p.1

theorem restore_meas (r : Fin (n+1)) : Measurable (restoreRow r) := by
  refine Measurable.of_eval fun p => ?_
  rcases p with ⟨i,j⟩
  suffices ∀ k, Measurable (fun z => restoreRow r z (k,j)) from this i
  rw [Fin.forall_iff_succAbove r]
  constructor
  · simp [restoreRow]
  · intro k
    simp only [restoreRow,Fin.insertNth_apply_succAbove]
    exact measurable_pi_apply _

abbrev Cylinders (n : ℕ) := Chart n × State (n+1)

def observe (r : Fin (n+1)) (q : Lifted (n+1)) : Cylinders n := (small r (flag q.1),q.2)

def recover (r : Fin (n+1)) (q : Cylinders n) : Lifted (n+1) :=
  (chooseFrame r (restoreRow r q.1) * Immersion.phase q.2,q.2)

theorem observe_meas (r : Fin (n+1)) : Measurable (observe r) :=
  ((omitRow r).continuous.measurable.comp ((coords_meas r).comp
    ((flag_continuous _).measurable.comp measurable_fst))).prodMk measurable_snd

theorem recover_meas (r : Fin (n+1)) : Measurable (recover r) := by
  have hm : Measurable (chooseFrame r) := by
    apply (entry_embedding _).measurable_comp_iff.mp
    exact Measurable.of_eval fun i => Measurable.of_eval fun j => chooseFrame_meas r i j
  exact ((hm.comp ((restore_meas r).comp measurable_fst)).mul
    ((Immersion.phase_cont _).measurable.comp measurable_snd)).prodMk measurable_snd

def cylinderPath (r : Fin (n+1)) (X : ℝ → Ω → FullFlag (n+1)) (A : ℝ → Ω → State (n+1))
    (t : ℝ) (ω : Ω) : Cylinders n := (small r (X t ω),A t ω)

theorem WithArea.strong_markov (h : WithArea P ℱ r X A) (hn : 0 < n) :
    ∃ K : ℝ≥0 → Kernel (Cylinders n) (Cylinders n),
      (∀ t, IsMarkovKernel (K t)) ∧ StrongTransition P ℱ (cylinderPath r X A) K := by
  obtain ⟨a,p⟩ := Immersion.reconstruct (by omega) h.diffusion h.initial
  have he := p.identify h.diffusion (h.diffusion.random_affine h.initial) (h.ito hn) h.continuous
  have hi := p.projection.mono fun _ hw t ht => (hw t ht).1
  apply flow_transition p.cont p.problem hi he h.adapted h.continuous (observe_meas r) (recover_meas r)
  filter_upwards [p.projection,he,p.wind_eq h.diffusion,h.diffusion.random_nonexit h.initial]
    with ω hp e ew hw t ht
  constructor
  · exact congrArg (fun W => (small r W,A t ω)) (hp t ht).2.1
  · unfold cylinderPath recover
    simp only [restore_small (hw t ht),Immersion.recovered_eq a r X ht ω,
      e t ht,ew t ht,Affine.lift,max_eq_left ht]
    rfl

/-- Line 829. A continuous strong Markov process, with the cylindrical
generator on all C² tests. -/
theorem WithArea.cylindrical (h : WithArea P ℱ r X A) (hn : 0 < n) :
    let Z := cylinderPath r X A
    (∀ᵐ ω ∂P, ContinuousOn (fun s => Z s ω) (Ici 0)) ∧
    (∃ K : ℝ≥0 → Kernel (Cylinders n) (Cylinders n),
      (∀ t, IsMarkovKernel (K t)) ∧ StrongTransition P ℱ Z K) ∧
    ∀ F : Joint.SmallSpace n → ℂ, ContDiff ℝ 2 F →
      GeneratorTest P ℱ (fun t ω => F (small r (X t ω),A t ω))
        (fun t ω => Joint.smallGenerator F (small r (X t ω)) (A t ω)) := by
  refine ⟨?_,h.strong_markov hn,h.joint_generator hn⟩
  filter_upwards [(h.diffusion.random_affine h.initial).paths,h.continuous] with ω hx ha
  exact ((omitRow r).continuous.comp_continuousOn hx).prodMk ha

/-- Line 872. A continuous strong Markov process with the joint generator,
the explicit transition and the conditional Gaussian law. -/
theorem WithArea.polar (h : WithArea P ℱ r X A) (hn : 0 < n) :
    let Y := flagWeights X r
    let Z := polarPath r X A
    (∀ᵐ ω ∂P, ContinuousOn (fun s => Z s ω) (Ici 0)) ∧
    (∃ K : ℝ≥0 → Kernel (PolarState n) (PolarState n),
      (∀ t, IsMarkovKernel (K t)) ∧ StrongTransition P ℱ Z K) ∧
    (∀ (s : ℝ≥0) (t : ℝ) (ht : 0 < t) (B : Set Ω), MeasurableSet[ℱ s] B →
      (P.restrict B).map (Z (s+t)) = ((P.restrict B).map (Z s)).bind (polarTransition hn ht)) ∧
    (∀ f : Coord (n+1) → Coord (n+1) → ℂ,
      (∀ z, z ∈ Gaussian.orthant (n+1) → ContDiffAt ℝ 2 (Function.uncurry f) z) →
      GeneratorTest P ℱ (fun t ω => f (Y t ω) (A t ω))
        (fun t ω => jointGenerator f (Y t ω) (A t ω))) ∧
    ∀ T : ℝ≥0, 0 < T → ∀ᵐ ω ∂P,
      Gaussian.Centered (Gaussian.kernel P Y A T ω) (sigma Y T ω) ∧
      Variation.Definite (sigma Y T ω) := by
  refine ⟨?_,h.strong_polar hn,fun s _ ht _ hb => h.markov hn s ht hb,h.radial_area hn⟩
  filter_upwards [h.diffusion.paths,h.continuous] with ω hx ha
  exact ((JacobiProcess.mass_cont r).comp_continuousOn hx).prodMk ha

end FlagAreas.Manuscript
