module

public import FlagAreas.Polar.Argument
public import FlagAreas.Polar.Radial

/-! The lifted angle equation on the lower triangular Brownian drivers. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Polar

open Driver Rotate

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {r : Fin n} {φ : Mat n → ℝ} {K : Coefficients n} {δ : ℝ}



variable {F : Family n} {d : Rates n} {Y : Noise n Ω}

variable (r k : Fin n)

def error (z : Mat n × Mat n) :=
  if pivotProduct r z.1 = 0 then 0 else remainderTerm (argStep r k) (angleField r k) z

theorem angle_smooth (i j : Fin n) : Smooth r (angleField r k i j) := by
  intro V h
  have H : ContDiff ℝ 2 (fun M : Mat n => noise (M r) k i j) :=
    (eval_smooth r k).comp (contDiff_id.mul (contDiff_const (c := direction i j)))
  exact Complex.imCLM.contDiff.contDiffAt.comp V
    (div_smooth H.contDiffAt (eval_smooth r k).contDiffAt ((pivotProduct_ne r V).mp h k))

theorem error_local : LocalPair r (error r k) := by
  constructor
  · intro z hz
    have H := (pivotProduct_smooth r).continuous.comp
      (continuous_fst (Y := Mat n))
    have hg : ContDiffAt ℝ 2 (Driver.firstOrder (angleField r k)) z := by
      unfold Driver.firstOrder
      exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        ((angle_smooth r k i j z.1 hz).comp z contDiffAt_fst).mul (increment_smooth _).contDiffAt
    apply (((arg_local r k).smooth z hz).sub hg).congr_of_eventuallyEq
    filter_upwards [H.continuousAt.eventually_ne hz] with p hp
    simp [error,show pivotProduct r p.1 ≠ 0 from hp,remainderTerm]
  · intro z hz; simp [error,hz]
  · intro V; simp [error,remainderTerm_diag (arg_local r k).diag]

theorem error_jet (hD : Standard D) (V : Frame n) (hv : InChart V r) (i j : Fin n) :
    Jet (fun s => error r k (V,flow V (D i j) s)) 0 0 (turn r k D V i j) := by
  have H := (arg_jet r k hD V hv i j).add
    ((first_jet (angleField r k) V (hD.skew i j)).scale (-1))
  simpa [error,(pivotProduct_ne r V).mpr hv,remainderTerm,sub_eq_add_neg] using H

variable {C : Cov n}

theorem angle_limit (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hi : Inside P U r) (hD : Standard D)
    (hm : ∀ W : Frame n, matrixData D (W r) = rowModel C (W r)) (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (meshSum (view (Driver.firstOrder (angleField r k))) U M) atTop
      (fun x => wind (rowPath U r) T x k) := by
  have H := vanishes p hp hi (error_local r k) (error_jet r k hD)
    (fun V _ => turn_sum r k V (hm V)) ht M
  have L := Driver.sub (arg_limit r k p hi ht M) H
  simp only [sub_zero] at L
  apply L.congr_left
  intro N
  filter_upwards [hi] with x hx
  unfold meshSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [increments,view,error,(pivotProduct_ne r _).mpr (hx _ (M.nonneg ht N j)),remainderTerm]

def AngularEquation (P : Measure Ω) (r : Fin n) (U : ℝ → Ω → Frame n) (Y : Noise n Ω) : Prop :=
  ∀ k T, 0 ≤ T → ∀ M : Mesh T, TendstoInMeasure P (itoSum (angular r k) U Y M) atTop
    (fun x => wind (rowPath U r) T x k)

theorem angular_equation (h : Transform P ℱ U (twist r) Y) (hc : Symmetric c)
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U) (hi : Inside P U r)
    (hD : Standard D) (hm : ∀ W : Frame n, matrixData D (W r) = rowModel C (W r)) :
    AngularEquation P r U Y := by
  intro k T ht M
  exact h.transfer (rotation r hc) p hp hi (angular_smooth r k) (pull_angular r k) ht M
    (angle_limit r k p hp hi hD hm ht M)


structure Equations (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (r : Fin n) (U : ℝ → Ω → Frame n)
    (Y : Noise n Ω) (c : Rates n) : Prop where
  inside : Inside P U r
  transform : Transform P ℱ U (twist r) Y
  brownian : Brownian P ℱ Y c
  radial : RadialEquation P r U Y
  angular : AngularEquation P r U Y

theorem equations (b : Solution P ℱ U B c a) (hc : Symmetric c)
    (hp : MatrixProblem D P ℱ U) (hi : Inside P U r)
    (hD : Standard D) (hm : ∀ W : Frame n, matrixData D (W r) = rowModel C (W r)) :
    AffineEquation P r U B ∧ ∃ Y, Equations P ℱ r U Y c := by
  obtain ⟨Y,h,hb,hr⟩ := radial_exists b hc hp hi hD hm
  exact ⟨b.recover.affine r b.continuous hp hD hi,Y,hi,h,hb,hr,
    angular_equation r h hc b.continuous hp hi hD hm⟩

end FlagAreas.Polar
