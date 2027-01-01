module

public import FlagAreas.Driver.Interval

/-! The two derivatives of a plane wave in the frozen frame. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

theorem wave_second {g : ℝ → ℝ} {v w : ℝ} (h : Jet g 0 v w) :
    deriv (deriv (fun t => wave (g t))) 0 = -(↑v)^2 + ↑w * Complex.I := by
  have H {s a : ℝ} (ha : HasDerivAt g a s) :
      HasDerivAt (fun t => wave (g t)) (wave (g s) * (↑a * Complex.I)) s :=
    (ha.ofReal_comp.mul_const Complex.I).cexp
  have k := (H h.velocity).mul (h.acceleration.ofReal_comp.mul_const Complex.I)
  have he : deriv (fun t => wave (g t)) =ᶠ[𝓝 0] fun t =>
      wave (g t) * (↑(deriv g t) * Complex.I) :=
    h.regular.mono fun _ hr => (H hr.hasDerivAt).deriv
  rw [(k.congr_of_eventuallyEq he).deriv,h.value,h.velocity.deriv]
  simp [wave,mul_pow,← sq]

theorem symbol (D : Directions n) (V : Frame n) {v w : Fin n → Fin n → ℝ}
    (h : ∀ i j, Jet (fun t => f (V,flow V (D i j) t)) 0 (v i j) (w i j)) :
    drift D f V V = -↑((∑ i, ∑ j, (v i j)^2)/2) +
      ↑((∑ i, ∑ j, w i j)/2) * Complex.I := by
  unfold drift matrixOperator plane
  simp only [wave_second (h _ _),Finset.sum_add_distrib,Finset.sum_neg_distrib,
    ← Finset.sum_mul,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_sum,
    Complex.ofReal_pow]
  ring

def pairing (K : Mat n) : Mat n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := metric K
    map_add' := by intros; simp [metric,mul_add]; ring
    map_smul' := by intros; simp [metric]; ring }

def adjoint (n : ℕ) : Mat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => Mᴴ
    map_add' := by intros; simp
    map_smul' := by intros; simp }

def increment (K : Mat n) (z : Mat n × Mat n) := metric K (z.1ᴴ * z.2 - 1)

theorem increment_smooth (K : Mat n) : ContDiff ℝ 2 (increment K) :=
  (pairing K).contDiff.comp (((adjoint n).contDiff.comp contDiff_fst).mul contDiff_snd |>.sub
    contDiff_const)

theorem increment_zero (K : Mat n) (V : Frame n) : increment K (V,V) = 0 := by
  simp [increment,show (V:Mat n)ᴴ * (V:Mat n) = 1 from Matrix.mem_unitaryGroup_iff'.mp V.property,metric]


theorem pairing_square {K H : Mat n} (hk : Skew K) (hh : Skew H) :
    metric K (H^2) = 0 := by
  have h := congrArg Complex.re (Matrix.trace_conjTranspose (K * H^2))
  rw [conjTranspose_mul,conjTranspose_pow,show Hᴴ = -H from hh,neg_sq,
    show Kᴴ = -K from hk,mul_neg,trace_neg,trace_mul_comm] at h
  simp at h
  unfold metric
  linarith

theorem increment_jet {K H : Mat n} (hk : Skew K) (hh : Skew H) (V : Frame n) :
    Jet (fun s => increment K (V,flow V H s)) 0 (metric K H) 0 := by
  have e : (fun s => increment K (V,flow V H s)) =
      fun s => pairing K (flow 1 H s - 1) := by
    ext s
    simp [increment,flow,← mul_assoc,show (V:Mat n)ᴴ * (V:Mat n) = 1 from Matrix.mem_unitaryGroup_iff'.mp V.property,
      pairing]
  rw [e]
  have h (s : ℝ) := (pairing K).hasFDerivAt.comp_hasDerivAt s
    ((flow_deriv 1 H s).sub_const (1 : Mat n))
  refine ⟨by simp, .of_forall fun s => (h s).differentiableAt, ?_, ?_⟩
  · have h0 := h 0
    simp only [flow_zero,OneMemClass.coe_one,one_mul] at h0
    exact h0
  · have h0 := (pairing K).hasFDerivAt.comp_hasDerivAt 0 ((flow_deriv 1 H 0).mul_const H)
    erw [flow_zero,OneMemClass.coe_one,one_mul,← sq,
      show pairing K (H^2) = 0 from pairing_square hk hh] at h0
    exact h0.congr_of_eventuallyEq (.of_forall fun s => (h s).deriv)

end FlagAreas.Driver
