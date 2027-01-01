module

public import FlagAreas.Gaussian.Increments

/-! Identification of a product of possibly degenerate Gaussian measures. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching FlagAreas.Geometry FlagAreas.Endpoint
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {Z W : ℝ → Ω → ℂ} {f g : Ω → ℂ} {u : Coord n} {b : ℝ} {k : Index n}
    {E : Set Ω} {S T : ℝ≥0}
    {B : Cov n} {U : ℝ → Ω → Frame n} {r : Fin n} {a : Coord n}
    {τ : ℕ → ℝ≥0} {v : ℕ → Coord n} {d : ℕ}

open ProbabilityTheory

def Independent (μ : Measure (Blocks n d)) (C : Fin d → Cov n) : Prop :=
  μ = Measure.pi (fun i => μ.map (fun z => z i)) ∧
  ∀ i, Centered (μ.map (fun z => z i)) (C i)

theorem joint_fourier (μ : Measure (Blocks n d)) (w : Frequencies n d) :
    charFun (μ.map (WithLp.toLp 2)) w = ∫ z, jointPhase w z ∂μ := by
  rw [charFun_apply,integral_map (WithLp.measurable_toLp _ _).aemeasurable
    (by fun_prop)]
  rfl

theorem single_fourier (μ : Measure (Blocks n d)) (i : Fin d) (v : State n) :
    charFun (μ.map (fun z => z i)) v =
      charFun (μ.map (WithLp.toLp 2)) (PiLp.single 2 i v : Frequencies n d) := by
  rw [joint_fourier,charFun_apply,integral_map (measurable_pi_apply i).aemeasurable
    (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with z
  unfold jointPhase
  symm
  rw [PiLp.inner_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem single_exp (C : Fin d → Cov n) (i : Fin d) (v : State n) :
    jointExp C (PiLp.single 2 i v) = (Real.exp (-(quadratic (C i) v / 2)) : ℂ) := by
  unfold jointExp
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj,quadratic]
  · simp

theorem independent_of_fourier {μ : Measure (Blocks n d)} [IsProbabilityMeasure μ]
    {C : Fin d → Cov n} (hs : ∀ i j k, C i j k = C i k j)
    (he : ∀ w : Frequencies n d, charFun (μ.map (WithLp.toLp 2)) w = jointExp C w) :
    Independent μ C := by
  have hm (i : Fin d) : IsProbabilityMeasure (μ.map (fun z => z i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  have hc (i : Fin d) (v : State n) : charFun (μ.map (fun z => z i)) v =
      (Real.exp (-(quadratic (C i) v / 2)) : ℂ) := by
    rw [single_fourier,he,single_exp]
  refine ⟨?_,fun i => centered_of_charFun (hs i) (hc i)⟩
  apply (charFun_eq_pi_iff (E := fun _ : Fin d => State n)).mp
  intro w
  rw [he]
  exact Finset.prod_congr rfl fun i _ => (hc i _).symm

theorem simultaneous_joint {K : Ω → Measure (Blocks n d)} [∀ x, IsProbabilityMeasure (K x)]
    {C : Ω → Fin d → Cov n} (hs : ∀ x i j k, C x i j k = C x i k j)
    (he : ∀ w : Frequencies n d, ∀ᵐ x ∂P,
      charFun ((K x).map (WithLp.toLp 2)) w = jointExp (C x) w) :
    ∀ᵐ x ∂P, Independent (K x) (C x) := by
  obtain ⟨v,hv⟩ := TopologicalSpace.exists_dense_seq (Frequencies n d)
  filter_upwards [ae_all_iff.mpr (fun k => he (v k))] with x hx
  have hc : Continuous (jointExp (C x)) := by
    unfold jointExp quadratic
    fun_prop
  exact independent_of_fourier (hs x) (congrFun (hv.equalizer (by fun_prop) hc (funext hx)))

end FlagAreas.Gaussian
