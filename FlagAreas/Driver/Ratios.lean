module

public import FlagAreas.Driver.Harmonic

/-! Explicit affine Itô coefficients, tested by arbitrary real linear forms on ℂ. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {r : Fin n} {φ : Mat n → ℝ} {K : Coefficients n} {δ : ℝ}


def Standard (D : Directions n) :=
  ∀ i j, D i j = direction i j ∨ i = j ∧ D i j = 0

theorem standard_full (n : ℕ) : Standard (direction (n := n)) := fun _ _ => .inl rfl

theorem standard_horizontal (n : ℕ) : Standard (horizontalDir (n := n)) := by
  intro i j
  by_cases h : i = j <;> simp [horizontalDir,h]

theorem Standard.skew (h : Standard D) : ∀ i j, Skew (D i j) := by
  intro i j
  rcases h i j with he|⟨_,he⟩
  · rw [he]; exact direction_skew i j
  simp [Skew,he]

theorem velocity_direction (K : Coefficients n) (V : Frame n) (i j : Fin n) :
    velocity K V (direction i j) = K i j V := by
  simp [velocity,metric_direction,ite_and]

theorem scalar_jet {z : ℝ → ℂ} {a v w : ℂ} (h : Jet z a v w) (L : ℂ →L[ℝ] ℝ) :
    Jet (fun s => L (z s) - L a) 0 (L v) (L w) := by
  have H (s : ℝ) (hs : DifferentiableAt ℝ z s) :=
    (L.hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt).sub_const (L a)
  refine ⟨by simp [h.value],h.regular.mono fun s hs => (H s hs).differentiableAt,
    (L.hasFDerivAt.comp_hasDerivAt 0 h.velocity).sub_const (L a),?_⟩
  exact (L.hasFDerivAt.comp_hasDerivAt 0 h.acceleration).congr_of_eventuallyEq
    (h.regular.mono fun s hs => (H s hs).deriv)

variable (r k j : Fin n) (L : ℂ →L[ℝ] ℝ)

def ratio (V : Mat n) := L (V k j / V r j)

def ratioField : Coefficients n := fun i l V =>
  L (((V * direction i l) k j - V k j / V r j * (V * direction i l) r j) / V r j)

theorem ratio_field (V : Frame n) (i l : Fin n) :
    ratioField r k j L i l V = L (affineNoise V r k j i l) := by
  rw [affineNoise,noise,projected_entry]
  rfl

theorem div_smooth {V : Mat n} {a z : Mat n → ℂ} (ha : ContDiffAt ℝ 2 a V)
    (hz : ContDiffAt ℝ 2 z V) (hne : z V ≠ 0) : ContDiffAt ℝ 2 (fun W => a W / z W) V := by
  simp only [div_eq_mul_inv]
  exact ha.mul (hz.inv hne)

theorem eval_smooth (k j : Fin n) : ContDiff ℝ 2 (fun M : Mat n => M k j) :=
  (Matrix.entryLinearMap ℝ ℂ k j).toContinuousLinearMap.contDiff

theorem ratio_smooth : Smooth r (ratio r k j L) := by
  intro V h
  exact L.contDiff.contDiffAt.comp V
    (div_smooth (eval_smooth k j).contDiffAt (eval_smooth r j).contDiffAt
      ((pivotProduct_ne r V).mp h j))

theorem ratioField_smooth (i l : Fin n) : Smooth r (ratioField r k j L i l) := by
  intro V h
  have hv := (pivotProduct_ne r V).mp h j
  have e := (eval_smooth r j).contDiffAt (x := V)
  have hc : ContDiff ℝ 2 (fun W : Mat n => W * direction i l) := contDiff_id.mul contDiff_const
  exact L.contDiff.contDiffAt.comp V
    (div_smooth (((eval_smooth k j).comp hc).contDiffAt.sub
      ((div_smooth (eval_smooth k j).contDiffAt e hv).mul
        ((eval_smooth r j).comp hc).contDiffAt)) e hv)


theorem accel_diag (V : Frame n) (hv : InChart V r) (i : Fin n) :
    affineAccel V r k j i i = 0 := by
  have H := (affine_jet V r hv k j i i).acceleration.deriv
  have e : (fun t => flow V (direction i i) t k j / flow V (direction i i) t r j) =
      fun _ => V k j / V r j := by
    funext t
    rw [show direction i i = vertical i by simp [direction]]
    exact congrFun (vertical_ratios V r i t) (k,j)
  rw [e] at H
  simpa using H.symm

theorem ratio_jet (hD : Standard D) (V : Frame n) (hv : InChart V r) (i l : Fin n) :
    Jet (fun s => change (ratio r k j L) (V,flow V (D i l) s)) 0
      (velocity (ratioField r k j L) V (D i l)) (L (affineAccel V r k j i l)) := by
  rcases hD i l with he|⟨rfl,he⟩
  · rw [he,velocity_direction,ratio_field]
    exact scalar_jet (affine_jet V r hv k j i l) L
  simp [he,accel_diag r k j V hv,velocity,metric,flow,change]
  exact ⟨rfl,.of_forall fun _ => differentiableAt_const _,hasDerivAt_const _ _,
    by simp; exact hasDerivAt_const _ _⟩

def AffineEquation (P : Measure Ω) (r : Fin n) (U : ℝ → Ω → Frame n) (B : Noise n Ω) :=
  ∀ (k j : Fin n) (L : ℂ →L[ℝ] ℝ) (T : ℝ), 0 ≤ T → ∀ M : Mesh T,
    TendstoInMeasure P (itoSum (ratioField r k j L) U B M) atTop
      (fun x => L (chart (U T x) r k j) - L (chart (U 0 x) r k j))

theorem Developed.affine (b : Developed P ℱ U B) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hD : Standard D) (hi : Inside P U r) :
    AffineEquation P r U B := by
  intro k j L T ht M
  exact b.harmonic p hp hD.skew hi (ratio_smooth r k j L) (ratioField_smooth r k j L)
    (w := fun V i l => L (affineAccel V r k j i l)) (ratio_jet r k j L hD)
    (fun V hv => by simp only [← map_sum,affine_drift V r hv,map_zero]) ht M


theorem Solution.affine (b : Solution P ℱ U B c a) {V : Frame n}
    (hn : 2 ≤ n) (hv : InChart V r) (init : ∀ᵐ x ∂P, U 0 x = V)
    (hp : MatrixProblem direction P ℱ U ∨ MatrixProblem horizontalDir P ℱ U) :
    Inside P U r ∧ AffineEquation P r U B := by
  rcases hp with hp|hp
  · have H := hp.nonexit (fun X => unitary_data X r) hn hv b.continuous.paths init
    exact ⟨H,b.recover.affine r b.continuous hp (standard_full n) H⟩
  have H := hp.nonexit (fun X => horizontal_data X r) hn hv b.continuous.paths init
  exact ⟨H,b.recover.affine r b.continuous hp (standard_horizontal n) H⟩

end FlagAreas.Driver
