module

public import FlagAreas.Immersion.Winding
public import FlagAreas.Immersion.History
public import FlagAreas.ConditionalArea

/-! Conditional Gaussian laws of area for global flag diffusions. -/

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

omit [IsProbabilityMeasure P] in
theorem Reconstruction.model (h : Reconstruction P ℱ X r a) :
    ChartModel P ℱ (recovered a r X) r 0 0 := by
  let U := recovered a r X
  have H : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → InChart (U t x) r :=
    h.projection.mono fun _ hx t ht => (hx t ht).1
  have p := h.cont.lift H
  have c := p.closed r
  have E : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → rowExp (logState 0 (rowPath U r) t x) = U t x r := by
    filter_upwards [H,h.initial,h.cont.paths] with x hx hi hc t ht
    funext j
    have e := increment_phase (z := fun s => U s x r j)
      ((continuous_subtypeVal.matrix_elem r j).comp_continuousOn hc) (fun s hs => hx s hs j) ht
    change Positive r (U 0 x) at hi
    rw [hi.2 j] at e
    simpa only [rowExp,logState,Pi.zero_apply,Complex.exp_add,← Complex.ofReal_exp,
      rowPath,Real.exp_log (norm_pos_iff.mpr (hx t ht j)),wind,max_eq_left ht,
      WithLp.ofLp_toLp] using e
  refine ⟨h.cont,⟨c.radial,c.angle,?_⟩,H,fun V => ⟨horizontalDir,horizontal_data V r⟩,?_,
    fun hf L => h.problem.chart (fun V => horizontal_data V r) h.cont 0 E hf L⟩
  · filter_upwards [H,c.paths] with x hx hp
    exact ⟨hp.1,hp.2.1,fun t ht j => ⟨weight_pos _ _ (hx t ht) j,(hp.2.2 t ht j).2⟩⟩
  filter_upwards [H,p.paths] with x hx hp
  apply continuousOn_pi.mpr
  intro j
  have hc := (((continuous_subtypeVal.matrix_elem r j).comp_continuousOn hp.1).norm).log
    (fun t ht => norm_ne_zero_iff.mpr (hx t ht j))
  have hw := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp_continuousOn hp.2
  exact hc.ofReal.add ((continuousOn_const.add hw).ofReal.mul continuousOn_const)

open Area

theorem Reconstruction.identify (h : Reconstruction P ℱ X r a) (p : Diffusion P ℱ X)
    (q : FlagDiffusion P ℱ r X) (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ x ∂P, ContinuousOn (fun t => A t x) (Ici 0)) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → A t x = wind (rowPath (recovered a r X) r) t x := by
  have H := h.realizes
  rw [← Measure.map_congr (Affine.lift_flags q)] at H
  obtain ⟨_,_,hc,hs⟩ := Affine.read q H
  have K := indistinguishable s hs.left c (hc.mono fun _ hx => hx.continuousOn)
  filter_upwards [K,h.wind_eq p,Affine.lift_flags q] with x hx hw he t ht
  rw [hx t ht,hw t ht,Affine.functional,he]

theorem gaussian_area (hn : 2 ≤ n) (p : Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ x ∂P, ContinuousOn (fun t => A t x) (Ici 0))
    (hm : ∀ t : ℝ≥0, Measurable (A t)) :
    Formula 0 P (flagWeights X r) A ∧ Conditional 0 P (flagWeights X r) A ∧
    ConditionalIncrements 0 P (flagWeights X r) A := by
  obtain ⟨a,h⟩ := reconstruct hn p hi
  have e := h.identify p (p.random_affine hi) s c
  have hy := masses_obs h.cont r
  have hz : Observed ℱ (flagWeights X r) := by
    intro t ht
    rw [Real.toNNReal_of_nonneg ht]
    exact (pivot_cont r).measurable.comp (p.adapted ⟨t,ht⟩)
  have he : ∀ᵐ x ∂P, ∀ t, 0 ≤ t →
      massPath (rowPath (recovered a r X) r) t x = flagWeights X r t x := by
    filter_upwards [h.projection] with x hx t ht
    rw [flagWeights,← (hx t ht).2.1,Geometry.projection,flag_weights]
    rfl
  have F : Formula 0 P (flagWeights X r) A := by
    intro T u
    refine (condExp_congr_ae ?_).trans (formula_congr hy hz he h.model.formula T u)
    filter_upwards [e] with x hx
    simp only [hx T T.coe_nonneg]
  have G : MeshFormula 0 P (flagWeights X r) A := by
    intro τ d T hτ ht w
    refine (condExp_congr_ae ?_).trans (mesh_congr hy hz he h.model.increments hτ ht w)
    filter_upwards [e] with x hx
    apply congrArg (jointPhase w)
    funext i
    exact congrArg₂ (· - ·) (hx _ (τ (i.val+1)).coe_nonneg) (hx _ (τ i.val).coe_nonneg)
  exact ⟨F,F.conditional hz hm (fun _ _ => rfl),G.conditional hz hm (fun _ _ => rfl)⟩

end FlagAreas.Immersion
