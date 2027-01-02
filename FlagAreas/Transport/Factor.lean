module

public import FlagAreas.Transport.Vertical

/-! Factorization into horizontal transport and vertical phases on the original space. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Transport

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

open FlagAreas.Normal
variable {B : Driver.Noise n Ω}

open Construction.Dyadic
variable [NeZero n] {V : ℝ → Ω → Frame n}

def spin (B : Driver.Noise n Ω) (t : ℝ) (x : Ω) : Torus n :=
  fun j => Circle.exp (Real.sqrt 2 * B j j t x)

theorem factor_fixed (h : MatrixProblem direction P ℱ U)
    (b : Driver.Solution P ℱ U B 1 n) (p : Lift P ℱ (projection U) (U 0) V) (ht : 0 ≤ T) :
    ∀ᵐ x ∂P, U T x = V T x * phaseMatrix (spin B T x) := by
  let M := Mesh.uniform T
  obtain ⟨a,ha,he⟩ := (p.converges ht M).exists_seq_tendsto_ae
  let Z (j : Fin n) (N : ℕ) (x : Ω) :=
    meshSum (view (localAngle j)) U M (a N) x - Real.sqrt 2 * B j j T x
  have H (j : Fin n) : TendstoInMeasure P (Z j) atTop (fun _ => 0) := by
    have H := (angle_vertical b.continuous h b.recover ht M j).comp ha.tendsto_atTop
    simpa only [Z,Function.comp_def,tendstoInMeasure_iff_measureReal_norm,sub_zero] using! H
  obtain ⟨d,hd,hd'⟩ := simultaneous H Finset.univ
  filter_upwards [he,hd',b.continuous.paths] with x hx hx' hp
  have L : Tendsto (fun k j =>
      Circle.exp (-(meshSum (view (localAngle j)) U M (a (d k)) x)))
      atTop (𝓝 (spin B T x)⁻¹) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have K := (hx' j (Finset.mem_univ _)).add_const (Real.sqrt 2 * B j j T x)
    simp only [Z,sub_add_cancel,zero_add] at K
    simpa only [Function.comp_def,spin,Pi.inv_apply,Circle.exp_neg] using!
      (Circle.exp.continuous.continuousAt.tendsto.comp K.neg)
  have K := tendsto_const_nhds (x := U T x) |>.mul ((Symmetry.phase_continuous.tendsto _).comp L)
  have E : V T x = U T x * phaseMatrix (spin B T x)⁻¹ := by
    apply tendsto_nhds_unique (hx.comp hd.tendsto_atTop)
    apply K.congr'
    exact ((ha.tendsto_atTop.comp hd.tendsto_atTop).eventually (predict_eq ht M x hp)).mono
      fun _ e => e.symm
  rw [E,mul_assoc,← Symmetry.phase_mul,inv_mul_cancel]
  have e : phaseMatrix (1 : Torus n) = 1 := by
    apply Subtype.ext
    change Matrix.diagonal (fun _ => (1 : ℂ)) = _
    exact Matrix.diagonal_one
  rw [e,mul_one]

theorem factor (h : MatrixProblem direction P ℱ U)
    (b : Driver.Solution P ℱ U B 1 n) (p : Lift P ℱ (projection U) (U 0) V) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → U t x = V t x * phaseMatrix (spin B t x) := by
  have H (k j : ℕ) := factor_fixed h b p (T := point k j) (by unfold point; positivity)
  filter_upwards [b.continuous.paths,p.frame.paths,b.drivers.paths,
    ae_all_iff.mpr fun k => ae_all_iff.mpr (H k)] with x hu hv hb he t ht
  have hc : ContinuousOn (fun s => spin B s x) (Ici 0) :=
    continuousOn_pi.mpr fun j => Circle.exp.continuous.comp_continuousOn
      (continuousOn_const.mul (hb j j).2)
  have hs : Tendsto (fun k => sample k t) atTop (𝓝[Ici 0] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨Construction.sample_limit ht,
      .of_forall fun k => (sample_bounds k ht).1.1⟩
  apply tendsto_nhds_unique ((hu t ht).tendsto.comp hs)
  exact (((hv.mul (Symmetry.phase_continuous.comp_continuousOn hc)) t ht).tendsto.comp hs).congr
    fun k => (he k (idx k t)).symm

end FlagAreas.Transport
