module

public import FlagAreas.Change.Jacobi

/-! The finite-time change-of-measure identity for the horizontal model. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Gaussian
open FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Patching
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Change

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t T : ℝ} {Y : ℝ → Ω → Coord n}
    {u x : Coord n} {B : Cov n} {E : Set Ω} {k : Index n}

variable [IsProbabilityMeasure P] {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}

theorem chart_model {a : Coord n} (hp : ChartModel P ℱ U r B a) (hv : InChart V r)
    (hi : ∀ᵐ ω ∂P, U 0 ω = V) (u : Coord n) :
    Model P ℱ (massPath (rowPath U r)) B u (weights V r) := by
  refine ⟨discount_tests hp u,?_,⟨fun i => pow_pos (norm_pos_iff.mpr (hv i)) _,weights_sum _ _⟩,
    .of_forall fun ω _ _ => ⟨weights_mem _ _,weights_sum _ _⟩⟩
  filter_upwards [hi] with ω hw
  change weights (U 0 ω) r = _
  rw [hw]

theorem horizontal (hp : MatrixProblem horizontalDir P ℱ U)
    (hn : 2 ≤ n) (hv : InChart V r) (p : ContinuousFrame P ℱ U)
    (hi : ∀ᵐ ω ∂P, U 0 ω = V) (u : Coord n) :
    Model P ℱ (massPath (rowPath U r)) 0 u (weights V r) :=
  chart_model (matrix_model hp (fun X => horizontal_data X r) hn hv p hi) hv hi u

omit [IsProbabilityMeasure P] in
theorem Model.change (p : Model P ℱ Y B u x) (ht : 0 ≤ t) (f : Ω → ℝ) :
    (∫ ω, f ω * exp (-(∫ s in (0:ℝ)..t, potential B u (Y s ω))) ∂P) =
      exp (-(exponent B u*t)) * radialWeight u x *
        ∫ ω, f ω / radialWeight u (Y t ω) ∂tilted P B u x Y t := by
  rw [tilted,integral_withDensity_eq_integral_toReal_smul (p.density_meas ht)
    (.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [p.positive,p.formula,p.paths] with ω hω hw hy
  rw [density,ENNReal.toReal_ofReal (hω t ht).le,smul_eq_mul,hw t ht,
    Real.exp_sub,Real.exp_neg,Real.exp_neg]
  have hx := (weight_pos u p.initial.1).ne'
  have hy' := (weight_pos u (fun i => ((hy.2.2 t ht).2 i).1)).ne'
  field_simp

def diagonal (u y : Coord n) := (∑ i, (1-y i) / y i * (u i)^2) / 2

def off (u : Coord n) := (∑ i, ∑ j ∈ Finset.univ.erase i, u i * u j) / 2

theorem cost_split (u y : Coord n) : potential 0 u y = diagonal u y + off u := by
  rw [potential,quadratic,diagonal,off,← add_div,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [Gaussian.cov,jointData,pow_two]
  exact Finset.sum_congr rfl fun j hj => by
    have hji := (Finset.mem_erase.mp hj).1
    simp [Gaussian.cov,jointData,Ne.symm hji]

omit [IsProbabilityMeasure P] in
theorem Model.horizontal_formula (p : Model P ℱ Y 0 u x) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → likelihood 0 u x Y t ω =
      exp ((rate u - off u)*t - ∫ s in (0:ℝ)..t, diagonal u (Y s ω)) *
        radialWeight u (Y t ω) / radialWeight u x := by
  filter_upwards [p.formula,p.paths] with ω hw hy t ht
  have hc : ContinuousOn (fun s => diagonal u (Y s ω)) (Ici 0) := by
    have hh : ContinuousOn (fun s => potential 0 u (Y s ω)) (Ici 0) := fun s hs =>
      (potential_cont 0 u (fun j => ((hy.2.2 s hs).2 j).1)).comp_continuousWithinAt
        (f := fun s => Y s ω) (hy.1 s hs)
    simpa only [Pi.sub_def,cost_split,add_sub_cancel_right] using hh.sub (g := fun _ => off u) continuousOn_const
  rw [hw t ht]
  simp_rw [cost_split]
  rw [intervalIntegral.integral_add (hc.mono (cut le_rfl ht)).intervalIntegrable
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    show exponent 0 u = rate u by simp [exponent,quadratic]]
  ring_nf

end FlagAreas.Change
