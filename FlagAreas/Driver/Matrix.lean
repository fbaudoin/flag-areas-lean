module

public import FlagAreas.Driver.Remainder

/-! Reconstruction of the unitary and horizontal matrix Itô equations in §3.1. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

def field (L : Mat n →L[ℝ] ℝ) : Coefficients n := fun i j V => L (V * direction i j)

theorem field_smooth (L : Mat n →L[ℝ] ℝ) (i j : Fin n) : ContDiff ℝ 2 (field L i j) :=
  L.contDiff.comp (contDiff_id.mul contDiff_const)

theorem field_velocity (L : Mat n →L[ℝ] ℝ) (V : Frame n) {H : Mat n} (hh : Skew H) :
    velocity (field L) V H = L ((V:Mat n) * H) := by
  have he (i j : Fin n) : metric (direction i j) H = metric H (direction i j) := by
    rw [metric,trace_mul_comm,metric]
  have k := congrArg (fun M => L ((V:Mat n) * M)) (expansion hh)
  simp only [combine,Matrix.mul_sum,Matrix.mul_smul,map_sum,map_smul,smul_eq_mul] at k
  simpa only [velocity,field,he,mul_comm (L _) _] using k

theorem field_jet (L : Mat n →L[ℝ] ℝ) (V : Frame n) {H : Mat n} (hh : Skew H) :
    Jet (fun s => change L (V,flow V H s)) 0 (velocity (field L) V H)
      (L ((V:Mat n) * H^2)) := by
  have h (s : ℝ) := (L.hasFDerivAt.comp_hasDerivAt s (flow_deriv V H s)).sub_const (L V)
  refine ⟨by simp [change], .of_forall fun s => (h s).differentiableAt, ?_, ?_⟩
  · rw [field_velocity L V hh]
    have h0 := h 0
    rw [flow_zero] at h0
    exact h0
  · have h0 := L.hasFDerivAt.comp_hasDerivAt 0 ((flow_deriv V H 0).mul_const H)
    rw [flow_zero,mul_assoc,← sq] at h0
    exact h0.congr_of_eventuallyEq (.of_forall fun s => (h s).deriv)

def Correction (D : Directions n) (a : ℝ) : Prop :=
  (∑ i, ∑ j, (D i j)^2) = (-(2*a)) • (1 : Mat n)

theorem full_correction (n : ℕ) : Correction (direction (n := n)) n := by
  unfold Correction
  rw [sum_direction_sq,← Complex.coe_smul]
  push_cast
  rfl

theorem horizontal_correction (n : ℕ) : Correction (horizontalDir (n := n)) (n-1 : ℝ) := by
  unfold Correction
  rw [sum_horizontal_sq,← Complex.coe_smul]
  push_cast
  rfl

theorem Correction.test (h : Correction D a) (L : Mat n →L[ℝ] ℝ) (V : Frame n) :
    (∑ i, ∑ j, L ((V:Mat n) * (D i j)^2)) / 2 = -a * L V := by
  simp only [← map_sum,← Matrix.mul_sum]
  rw [show (∑ i, ∑ j, (D i j)^2) = _ from h,Matrix.mul_smul,mul_one,map_smul,smul_eq_mul]
  ring

def Ito (P : Measure Ω) (U : ℝ → Ω → Frame n) (B : Noise n Ω) (a : ℝ) :=
  ∀ L : Mat n →L[ℝ] ℝ, Equation P U B L (field L) (fun V => -a * L V)

theorem Developed.ito (b : Developed P ℱ U B) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hD : ∀ i j, Skew (D i j)) (ha : Correction D a) :
    Ito P U B a := by
  intro L
  exact b.equation p hp hD L.contDiff (field_smooth L)
    (continuous_const.mul (L.continuous.comp continuous_subtypeVal))
    (w := fun V i j => L ((V:Mat n) * (D i j)^2))
    (fun V i j => field_jet L V (hD i j)) (ha.test L)


structure Solution (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (U : ℝ → Ω → Frame n)
    (B : Noise n Ω) (c : Rates n) (a : ℝ) : Prop where
  continuous : ContinuousFrame P ℱ U
  drivers : Brownian P ℱ B c
  recover : Developed P ℱ U B
  equation : Ito P U B a

theorem solve (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hD : ∀ i j, Skew (D i j)) (hd : Diagonal D c) (ha : Correction D a) :
    ∃ B, Solution P ℱ U B c a := by
  obtain ⟨B,hb,h⟩ := brownian_exists p hp hD hd
  exact ⟨B,p,h,hb,hb.ito p hp hD ha⟩

theorem full (p : ContinuousFrame P ℱ U) (hp : MatrixProblem direction P ℱ U) :
    ∃ B, Solution P ℱ U B 1 n :=
  solve p hp direction_skew (full_diagonal n) (full_correction n)

theorem horizontal (p : ContinuousFrame P ℱ U) (hp : MatrixProblem horizontalDir P ℱ U) :
    ∃ B, Solution P ℱ U B (off n) (n-1 : ℝ) :=
  solve p hp horizontalDir_skew (horizontal_diagonal n) (horizontal_correction n)

end FlagAreas.Driver
