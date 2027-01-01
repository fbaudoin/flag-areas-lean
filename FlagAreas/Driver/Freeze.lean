module

public import FlagAreas.Driver.Product

/-! Freezing the frame and a bounded complex multiplier at a mesh point. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

def plane (f : Mat n × Mat n → ℝ) (z : Mat n × Mat n) := wave (f z)

def drift (D : Directions n) (f : Mat n × Mat n → ℝ) (V W : Frame n) :=
  matrixOperator D (fun M => plane f (V,M)) W

theorem plane_smooth (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (plane f) :=
  ((Complex.ofRealCLM.contDiff.comp hf).mul contDiff_const).cexp

theorem drift_cont (D : Directions n) (hf : ContDiff ℝ 2 f) :
    Continuous (Function.uncurry (drift D f)) :=
  parameter_drift continuous_subtypeVal (plane_smooth hf) D

theorem view_cont (hf : ContDiff ℝ 2 f) : Continuous (Function.uncurry (view f)) :=
  hf.continuous.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_subtypeVal.comp continuous_snd))

theorem op_mul (D : Directions n) (H : Mat n → ℂ) (V : Frame n) (c : ℂ) :
    matrixOperator D (fun M => c * H M) V = c * matrixOperator D H V := by
  simp only [matrixOperator,deriv_const_mul_field',← Finset.mul_sum,mul_div_assoc]

abbrev Disk := ↥(Metric.closedBall (0:ℂ) 1)

theorem mult_cont {R : Type*} [TopologicalSpace R] {K : R → R → ℂ}
    (hk : Continuous (Function.uncurry K)) :
    Continuous (Function.uncurry (fun (z : R × Disk) (V : R) => (z.2:ℂ) * K z.1 V)) := by
  have H : Continuous (fun z : (R × Disk) × R => (z.1.2:ℂ)) :=
    continuous_subtypeVal.comp continuous_fst.snd
  exact H.mul (hk.comp (continuous_fst.fst.prodMk continuous_snd))

theorem frozen [IsProbabilityMeasure P] (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hf : ContDiff ℝ 2 f)
    (hz : ∀ V : Frame n, f (V,V) = 0)
    (hs : 0 ≤ s) (ht : s ≤ t) {c : Ω → ℂ} (hm : Measurable[ℱ s.toNNReal] c)
    (hb : ∀ x, ‖c x‖ ≤ 1) :
    let Y := fun x => c x * (wave (view f (U s x) (U t x)) - 1 -
      correction (drift D f) U s t (U s x) x)
    Integrable Y P ∧ ∫ x, Y x ∂P = 0 := by
  let Z (x : Ω) : Disk := ⟨c x,by simpa [Metric.mem_closedBall] using hb x⟩
  have HZ : StronglyMeasurable[ℱ s.toNNReal] Z := by
    let _ := ℱ s.toNNReal
    have hZ : Measurable Z := Measurable.subtype_mk hm
    exact hZ.stronglyMeasurable
  let F (z : Frame n × Disk) (V : Frame n) := (z.2:ℂ) * plane f (z.1,V)
  let G (z : Frame n × Disk) (V : Frame n) := (z.2:ℂ) * drift D f z.1 V
  have hf' : Continuous (fun z : Frame n × Frame n => plane f (z.1,z.2)) :=
    (plane_smooth hf).continuous.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd))
  have hF : Continuous (Function.uncurry F) :=
    mult_cont (K := fun V W : Frame n => plane f (V,W)) hf'
  have hG : Continuous (Function.uncurry G) := mult_cont (drift_cont D hf)
  have h (z : Frame n × Disk) :
      LocalTest P ℱ (fun r x => F z (U r x)) (fun r x => G z (U r x)) := by
    have H := hp (fun M => (z.2:ℂ) * plane f (z.1,M))
      (contDiff_const.mul ((plane_smooth hf).comp (contDiff_const.prodMk contDiff_id)))
    simp_rw [op_mul] at H
    exact H
  have H := freeze_test hF hG h p.paths hs ht ((frame_observed p s hs).prodMk HZ)
  simp only [F,G,Z,plane,hz,show wave 0 = 1 by simp [wave],correction,
    intervalIntegral.integral_const_mul,← mul_sub] at H
  exact H

end FlagAreas.Driver
