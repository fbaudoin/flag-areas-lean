module

public import FlagAreas.Immersion.Reconstruct

/-! The pivot arguments of the recovered frame are precisely the stochastic areas. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Immersion

open FlagAreas.Normal FlagAreas.Construction
open scoped ENNReal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 k}
    {Y : ℝ → Γ → FullFlag n} {V' : ℝ → Γ → Frame n}
    {s t : ℝ} {A : Set Ω} {B : Set Γ} {w : Ω → ℝ≥0∞}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open PathArea Symmetry

variable {a : Selection n}

open Area Construction.Dyadic

theorem area_zero (a : Selection n) (r : Fin n) (z : Paths n) : area a r 0 z = 0 := by
  have H : raw a r 0 z = 0 := by
    ext j
    simp [PathArea.raw,chartSum,endpointSum,partitionSum,Mesh.uniform,grid,endpointStep,leftStep]
    exact tendsto_const_nhds.limUnder_eq
  simp [area,version,sample,idx,point,H]
  exact tendsto_const_nhds.limUnder_eq

theorem angle_unique {Z : ℝ → ℂ} {b : ℝ → ℝ}
    (hc : ContinuousOn Z (Ici 0)) (hn : ∀ t, 0 ≤ t → Z t ≠ 0)
    (hb : ContinuousOn b (Ici 0)) (h0 : b 0 = 0)
    (he : ∀ t, 0 ≤ t → (‖Z t‖ : ℂ) * Complex.exp (↑(b t) * Complex.I) = Z t)
    (ht : 0 ≤ t) : increment Z t = b t := by
  let L (s : ℝ) : ℂ := ↑(Real.log ‖Z s‖) + ↑(b s) * Complex.I
  have H : ContinuousOn L (Ici 0) :=
    (hc.norm.log (fun s hs => norm_ne_zero_iff.mpr (hn s hs))).ofReal.add
      (hb.ofReal.mul continuousOn_const)
  have E (s : ℝ) (hs : s ∈ Icc 0 t) : Complex.exp (L s) = Z s := by
    unfold L
    rw [Complex.exp_add,← Complex.ofReal_exp,Real.exp_log (norm_pos_iff.mpr (hn s hs.1))]
    exact he s hs.1
  rw [increment_eq ht (H.mono Icc_subset_Ici_self) E]
  simp [L,h0]

theorem pivot_phase (hw : W ∈ Normal.interior r) (b : State n) (j : Fin n) :
    (‖(frame r W * phase b) r j‖ : ℂ) * Complex.exp (↑(b j) * Complex.I) =
      (frame r W * phase b) r j := by
  have H := Complex.norm_mul_exp_arg_mul_I (frame r W r j)
  rw [(frame_spec hw).2.2.1,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] at H
  rw [phase,rotate_entry,norm_mul,Circle.norm_coe,mul_one,H,Circle.coe_exp]

omit [IsProbabilityMeasure P] in
theorem Reconstruction.wind_eq (h : Reconstruction P ℱ X r a) (p : Diffusion P ℱ X) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → wind (rowPath (recovered a r X) r) t x =
      area a r t (Affine.flags X x) := by
  have hc := (ae_of_ae_map p.meas.aemeasurable h.realizes.regular).mono fun _ hx =>
    area_continuous a r hx
  filter_upwards [h.projection,h.cont.paths,hc] with x hx hp ha t ht
  ext j
  simp only [wind,WithLp.ofLp_toLp,max_eq_left ht,rowPath]
  apply angle_unique (b := fun s => area a r s (Affine.flags X x) j)
    ((continuous_subtypeVal.matrix_elem r j).comp_continuousOn hp)
    (fun s hs => (hx s hs).1 j) (((PiLp.continuous_apply 2 _ j).comp ha).continuousOn)
    (by simp [area_zero]) _ ht
  intro s hs
  have hw : X s x ∈ Normal.interior r := by
    rw [← (hx s hs).2.1,Geometry.projection,Normal.interior,mem_ofPred_eq,flag_weights]
    exact weight_pos _ _ (hx s hs).1
  simp only [Function.comp_apply,recovered_eq a r X hs,Affine.lift,max_eq_left hs]
  exact pivot_phase hw (area a r s (Affine.flags X x)) j

end FlagAreas.Immersion
