module

public import FlagAreas.Transport.Main
public import FlagAreas.Bundle.Rotate

/-! Recovering vertical Brownian motion from consecutive overlaps. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Transport

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

open FlagAreas.Normal
variable {B : Driver.Noise n Ω}

def defect (j : Fin n) (p : Mat n × Mat n) :=
  localAngle j p - (overlap p.1 p.2 j).im

theorem defect_smooth (j : Fin n) : ContDiff ℝ 2 (defect j) :=
  (angle_smooth j).sub (Complex.imCLM.contDiff.comp (overlap_smooth j))

theorem defect_jet (V : Frame n) (H : Mat n) (h : Skew H) (j : Fin n) :
    Jet (fun s => defect j (V,flow V H s)) 0 0 0 := by
  have K : Jet (fun s => overlap V (flow V H s) j) 1 (H j j) ((H^2) j j) := by
    have he (A : Mat n) : entry ((1 : Frame n) j) j A = A j j := by
      change ((1 : Mat n) * A) j j = _
      rw [one_mul]
    simp_rw [overlap_flow]
    have k := entry_flow (1 : Frame n) H j j
    rw [he,he] at k
    simpa using k
  have hr : (H j j).re = 0 := by
    have e := congrArg (fun A : Mat n => (A j j).re) (show Hᴴ = -H from h)
    simp at e
    linarith
  have hz : ((H j j)^2).im = 0 := by simp [sq,hr]
  have hk := (K.phase 0 one_ne_zero).add (K.imag.scale (-1))
  simp only [localPhase,zero_add,div_one,Complex.sub_im,hz,sub_zero,
    Complex.one_im,neg_one_mul,add_neg_cancel,neg_zero] at hk
  apply hk.congr
  have ht := K.velocity.continuousAt.tendsto
  rw [K.value] at ht
  filter_upwards [ht.eventually local_eq] with t he
  simp only [defect,localAngle,he.2,sub_eq_add_neg]


theorem angle_vertical (p : ContinuousFrame P ℱ U) (h : MatrixProblem direction P ℱ U)
    (b : Driver.Developed P ℱ U B) (ht : 0 ≤ T) (M : Mesh T) (j : Fin n) :
    TendstoInMeasure P (meshSum (view (localAngle j)) U M) atTop
      (fun x => Real.sqrt 2 * B j j T x) := by
  have H : Driver.Centered direction (defect j) (fun _ => 0) :=
    Driver.centered_of_jets (fun V i k => defect_jet V _ (direction_skew i k) j) (by simp)
  have he : Driver.timeIntegral (fun _ => 0) U T = fun _ => 0 := by
    funext; simp [Driver.timeIntegral]
  have hv := H.converges p h (defect_smooth j)
    (fun V => by simp [defect,localAngle]) continuous_const ht M
  rw [he] at hv
  have hs (V W : Frame n) : Bundle.step 0 j V W = (overlap V W j).im := by
    simp only [Bundle.step,zero_mul,add_zero,sub_zero,one_mul,map_sub,
      Pi.sub_apply,Bundle.self]
    rfl
  have L := Driver.add hv (Bundle.integral b ht M 0 j)
  simpa only [meshSum,increments,view,defect,hs,Finset.sum_sub_distrib,
    sub_add_cancel,zero_add] using! L

end FlagAreas.Transport
