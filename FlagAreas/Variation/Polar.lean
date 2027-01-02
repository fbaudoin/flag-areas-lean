module

public import FlagAreas.Variation.Steps
public import FlagAreas.Immersion.Gaussian

/-! Quadratic covariations of pivot masses and winding angles. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Variation

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {M : Mesh T} {r : Fin n} [IsProbabilityMeasure P]


open Polar

variable {B : Cov n} (j k : Fin n)

theorem energies (hd : Standard D) (V : Frame n) (hv : InChart V r)
    (h : matrixData D (V r) = rowModel B (V r)) :
    energy D (massField r j) (massField r k) V = (jointData (weights V r)).rr j k ∧
    energy D (massField r j) (angleField r k) V = 0 ∧
    energy D (angleField r j) (angleField r k) V = Gaussian.cov B (weights V r) j k := by
  have em (l i q : Fin n) : velocity (massField r l) V (D i q) =
      2 * (conj (V r l) * entry (V r) l (D i q)).re :=
    vel hd _ _ _ _ (fun H => 2 * (conj (V r l) * entry (V r) l H).re) (by simp) rfl
  have ea (l i q : Fin n) : velocity (angleField r l) V (D i q) =
      (entry (V r) l (D i q) / V r l).im :=
    vel hd _ _ _ _ (fun H => (entry (V r) l H / V r l).im) (by simp) rfl
  have h₁ := congrArg (fun c : RowData n => (c.polar (V r)).rr j k) h
  have h₂ := congrArg (fun c : RowData n => (c.polar (V r)).ra j k) h
  have h₃ := congrArg (fun c : RowData n => (c.polar (V r)).aa j k) h
  simp only [matrixData_sum,sumRows_polar,sumData,singleRow_polar,curveData,
    model_aa _ _ (weight_pos V r hv),model_rr,model_ra] at h₁ h₂ h₃
  simp only [energy,em,ea]
  exact ⟨h₁,h₂,h₃⟩

def RealBracket (P : Measure Ω) (X Y R : ℝ → Ω → ℝ) : Prop :=
  ∀ T, 0 ≤ T → ∀ M : Mesh T,
    TendstoInMeasure P (Stratonovich.bracket X Y M) atTop
      (fun x => ∫ s in (0:ℝ)..T, R s x)

structure PolarBrackets (P : Measure Ω) (X : ℝ → Ω → Coord n) (A : ℝ → Ω → State n)
    (B : Cov n) : Prop where
  rr : ∀ j k, RealBracket P (fun s x => X s x j) (fun s x => X s x k)
    (fun s x => (jointData (X s x)).rr j k)
  ra : ∀ j k, RealBracket P (fun s x => X s x j) (fun s x => A s x k) (fun _ _ => 0)
  aa : ∀ j k, RealBracket P (fun s x => A s x j) (fun s x => A s x k)
    (fun s x => Gaussian.cov B (X s x) j k)

theorem polar (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hi : Inside P U r) (hd : Standard D)
    (hm : ∀ V : Frame n, matrixData D (V r) = rowModel B (V r)) :
    PolarBrackets P (massPath (rowPath U r)) (wind (rowPath U r)) B := by
  have mx (j : Fin n) (s : ℝ) (hs : 0 ≤ s) :
      Measurable (fun x => massPath (rowPath U r) s x j) :=
    (measurable_pi_apply j).comp ((Gaussian.masses_obs p r s hs).mono (ℱ.le _) le_rfl)
  have ma (j : Fin n) (s : ℝ) (_ : 0 ≤ s) :
      Measurable (fun x => wind (rowPath U r) s x j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable.comp (Mixture.wind_meas p r s)
  have sm (l i j : Fin n) : Smooth r (massField r l i j) :=
    fun _ _ => (massField_smooth r l i j).contDiffAt
  constructor <;> intro j k T ht M
  · refine TendstoInMeasure.congr (fun _ => .rfl) ?_
      (steps_limit p ht (mass_local r j) (mass_local r k) (mx j) (mx k)
        (mass_steps r j hi ht M) (mass_steps r k hi ht M)
        (pair_limit p hp hi (mass_local r j) (mass_local r k) (sm j) (sm k)
          (mass_step_jet r j hd) (mass_step_jet r k hd) ht M))
    filter_upwards [hi] with x hx
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    exact (energies j k hd _ (hx s hs.1) (hm _)).1
  · refine TendstoInMeasure.congr (fun _ => .rfl) ?_
      (steps_limit p ht (mass_local r j) (arg_local r k) (mx j) (ma k)
        (mass_steps r j hi ht M) (angle_steps r k p hi ht M)
        (pair_limit p hp hi (mass_local r j) (arg_local r k) (sm j) (angle_smooth r k)
          (mass_step_jet r j hd) (arg_jet r k hd) ht M))
    filter_upwards [hi] with x hx
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    exact (energies j k hd _ (hx s hs.1) (hm _)).2.1
  · refine TendstoInMeasure.congr (fun _ => .rfl) ?_
      (steps_limit p ht (arg_local r j) (arg_local r k) (ma j) (ma k)
        (angle_steps r j p hi ht M) (angle_steps r k p hi ht M)
        (pair_limit p hp hi (arg_local r j) (arg_local r k) (angle_smooth r j) (angle_smooth r k)
          (arg_jet r j hd) (arg_jet r k hd) ht M))
    filter_upwards [hi] with x hx
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    exact (energies j k hd _ (hx s hs.1) (hm _)).2.2


omit [IsProbabilityMeasure P] in
theorem RealBracket.replace {X Y R X' Y' R' : ℝ → Ω → ℝ} (h : RealBracket P X Y R)
    (e : ∀ᵐ x ∂P, ∀ s, 0 ≤ s →
      X s x = X' s x ∧ Y s x = Y' s x ∧ R s x = R' s x) :
    RealBracket P X' Y' R' := by
  intro T ht M
  refine TendstoInMeasure.congr (fun N => ?_) ?_ (h T ht M)
  · filter_upwards [e] with x hx
    refine Finset.sum_congr rfl fun l _ => ?_
    have h₁ := hx _ (M.nonneg ht N l)
    have h₂ := hx _ (M.nonneg ht N (l+1))
    rw [h₁.1,h₂.1,h₁.2.1,h₂.2.1]
  filter_upwards [e] with x hx
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht] at hs
  exact (hx s hs.1).2.2

theorem flag_polar (hn : 2 ≤ n) {X : ℝ → Ω → FullFlag n} {A : ℝ → Ω → State n}
    (p : Normal.Diffusion P ℱ X) (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ x ∂P, ContinuousOn (fun t => A t x) (Ici 0)) :
    PolarBrackets P (flagWeights X r) A 0 := by
  obtain ⟨a,h⟩ := Immersion.reconstruct hn p hi
  let U := Immersion.recovered a r X
  have K : Inside P U r := h.projection.mono fun _ hx t ht => (hx t ht).1
  have H := polar h.cont h.problem K (standard_horizontal n) (fun V => horizontal_data V r)
  have e := h.identify p (p.random_affine hi) s c
  have he : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → massPath (rowPath U r) t x = flagWeights X r t x := by
    filter_upwards [h.projection] with x hx t ht
    rw [flagWeights,← (hx t ht).2.1,Geometry.projection,flag_weights]
    rfl
  constructor <;> intro j k
  · apply (H.rr j k).replace
    filter_upwards [he] with x hx t ht
    rw [hx t ht]
    exact ⟨rfl,rfl,rfl⟩
  · apply (H.ra j k).replace
    filter_upwards [he,e] with x hx ha t ht
    rw [hx t ht,ha t ht]
    exact ⟨rfl,rfl,rfl⟩
  apply (H.aa j k).replace
  filter_upwards [he,e] with x hx ha t ht
  rw [hx t ht,ha t ht]
  exact ⟨rfl,rfl,rfl⟩

end FlagAreas.Variation
