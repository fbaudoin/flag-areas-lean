module

public import FlagAreas.Immersion.Gaussian
public import FlagAreas.Joint.Tests

/-! Compactly supported joint tests on the original filtered space. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Patching FlagAreas.Gaussian
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Immersion

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {Y Z : ℝ → Ω → Coord n} {T : ℝ≥0}
    {A : ℝ → Ω → State n} {B : Cov n}

open FlagAreas.Normal FlagAreas.Construction FlagAreas.PathArea

variable {X : ℝ → Ω → FullFlag n} {r : Fin n} {a : Selection n}
    [IsProbabilityMeasure P]

open Area Joint

omit [IsProbabilityMeasure P] in
theorem Reconstruction.log_eq (h : Reconstruction P ℱ X r a) (p : Diffusion P ℱ X) :
    let U := recovered a r X
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → rowExp (logState 0 (rowPath U r) t x) = U t x r := by
  let U := recovered a r X
  filter_upwards [h.projection,h.wind_eq p] with x hx hw t ht
  have he := (hx t ht).1
  have hi : X t x ∈ Normal.interior r := by
    rw [← (hx t ht).2.1,Geometry.projection,Normal.interior,mem_ofPred_eq,flag_weights]
    exact weight_pos _ _ he
  funext j
  simp only [rowExp,logState,Pi.zero_apply,zero_add,Complex.exp_add,← Complex.ofReal_exp,
    rowPath,Real.exp_log (norm_pos_iff.mpr (he j)),hw t ht]
  simp only [recovered_eq a r X ht,Affine.lift,max_eq_left ht]
  exact pivot_phase hi (area a r t (Affine.flags X x)) j

theorem Reconstruction.joint (h : Reconstruction P ℱ X r a) (p : Diffusion P ℱ X)
    (q : FlagDiffusion P ℱ r X) (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ x ∂P, ContinuousOn (fun t => A t x) (Ici 0))
    (ha : ∀ t : ℝ≥0, Measurable[ℱ t] (A t)) : Problem P ℱ r X A := by
  intro F hf hs
  refine chart_test (Joint.bounded q ha c hf hs) (h.cont.observed r 0) univ ?_
    (h.model.paths.mono fun _ hx => ⟨hx,fun _ _ => mem_univ _⟩)
    (state_observed q ha hf.continuous) (state_observed q ha (generator_cont r hf))
  intro L _
  obtain ⟨δ,f,g,hd,hf,hb,hc,he⟩ := Joint.local_test h.cont h.problem 0 hf (h.log_eq p) L
  refine ⟨δ,f,g,hd,hf,hb,hc,?_⟩
  filter_upwards [he,h.projection,h.identify p q s c] with x hx hp hw t ht hδ
  have heq : Geometry.coordinates (Geometry.projection (recovered a r X)) r t x =
      Geometry.coordinates X r t x := by unfold Geometry.coordinates; rw [(hp t ht).2.1]
  simpa only [Joint.state,heq,hw t ht] using hx t ht hδ

end FlagAreas.Immersion
