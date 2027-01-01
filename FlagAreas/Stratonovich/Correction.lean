module

public import FlagAreas.Stratonovich.Bracket

/-! The half-bracket correction of the matrix SDE in §3.1. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Stratonovich

open Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable (L : Mat n →L[ℝ] ℝ)

def cross (z : Mat n × Mat n) :=
  ∑ i, ∑ j, change (field L i j) z * increment (direction i j) z

theorem smooth_cross : ContDiff ℝ 2 (cross L) :=
  ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (((field_smooth L i j).comp contDiff_snd).sub
      ((field_smooth L i j).comp contDiff_fst)).mul (increment_smooth _)

theorem cross_jet (V : Frame n) {H : Mat n} (hh : Skew H) :
    Jet (fun s => cross L (V,flow V H s)) 0 0 (2 * L ((V:Mat n)*H^2)) := by
  let R (i j : Fin n) : Mat n →L[ℝ] ℝ :=
    L.comp ((ContinuousLinearMap.mul ℝ (Mat n)).flip (direction i j))
  have J (i j : Fin n) : Jet
      (fun s => change (field L i j) (V,flow V H s) * increment (direction i j) (V,flow V H s))
      0 0 (2 * (L ((V:Mat n)*H*direction i j) * metric (direction i j) H)) := by
    have h := field_jet (R i j) V hh
    rw [field_velocity _ _ hh] at h
    exact product_jet h (increment_jet (direction_skew i j) hh V)
  have K := second_sum Finset.univ fun i => second_sum Finset.univ fun j => J i j
  have he (i j : Fin n) : metric (direction i j) H = metric H (direction i j) := by
    rw [metric,trace_mul_comm,metric]
  have E := congrArg (fun M => L ((V:Mat n)*H*M)) (expansion hh)
  simp only [combine,Matrix.mul_sum,Matrix.mul_smul,map_sum,map_smul,smul_eq_mul] at E
  simp only [← Finset.mul_sum,mul_comm (L _) (metric _ _),he,E,mul_assoc (V:Mat n) H H,← sq] at K
  exact K

theorem cross_limit (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hd : ∀ i j, Skew (D i j)) (ha : Correction D a)
    (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (meshSum (view (cross L)) U M) atTop
      (timeIntegral (fun V => 2 * (-a * L V)) U T) := by
  have H : Centered D (cross L) (fun V => 2 * (-a * L V)) := by
    refine centered_of_jets (fun V i j => cross_jet L V (hd i j)) ?_
    intro V
    rw [← ha.test L V]
    simp only [← Finset.mul_sum]
    ring
  exact H.converges p hp (smooth_cross L) (fun V => by simp [cross,Driver.increment_zero])
    (by fun_prop) ht M


def applied (U : ℝ → Ω → Frame n) (i j : Fin n) (t : ℝ) (x : Ω) :=
  field L i j (U t x)

def correctionSum (U : ℝ → Ω → Frame n) (B : Noise n Ω) (M : Mesh T) (N : ℕ) (x : Ω) :=
  ∑ i, ∑ j, bracket (B i j) (applied L U i j) M N x

theorem correction_close (b : Developed P ℱ U B)
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (ht : 0 ≤ T) (M : Mesh T) :
    Close P (meshSum (view (cross L)) U M) (correctionSum L U B M) := by
  have K (i j : Fin n) := field_smooth L i j
  have H := Driver.sum Finset.univ fun i _ => Driver.sum Finset.univ fun j _ =>
    mix (b i j) (increment_smooth _) (Driver.increment_zero _)
      (g := change (field L i j)) (((K i j).comp contDiff_snd).sub ((K i j).comp contDiff_fst))
      (fun V => sub_self _) p hp ht M
  simp only [Finset.sum_const_zero] at H
  apply close_diff.mpr
  apply H.congr_left
  intro N
  filter_upwards with x
  simp only [error,sample,view,meshSum,increments,correctionSum,bracket,cross,change,applied]
  symm
  rw [Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end FlagAreas.Stratonovich
