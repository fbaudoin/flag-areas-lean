module

public import FlagAreas.Variation.Probe

/-! Complex affine covariations on arbitrary deterministic partitions. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Variation

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {M : Mesh T} {r : Fin n} [IsProbabilityMeasure P]

abbrev End := ℂ →L[ℝ] ℂ

def part (C : End) (b : Bool) : Probe :=
  if b then Complex.imCLM.comp C else Complex.reCLM.comp C

def scalar (b : Bool) : ℂ := if b then Complex.I else 1

def factor (p : Bool × Bool) := scalar p.1 * scalar p.2


theorem expand (C D : End) (z w : ℂ) :
    (∑ p : Bool × Bool, factor p * ↑(part C p.1 z * part D p.2 w)) = C z * D w := by
  have H (F : End) (a : ℂ) : ∑ b, scalar b * ↑(part F b a) = F a := by
    simp [scalar,part,add_comm]
    rw [mul_comm,Complex.re_add_im]
  rw [← H C z,← H D w,Finset.sum_mul_sum,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    simp only [factor,Complex.ofReal_mul]; ring

def bracket (C E : End) (X Y : ℝ → Ω → ℂ) (M : Mesh T) (N : ℕ) (x : Ω) :=
  ∑ i ∈ Finset.range (M.size N),
    C (X (M.time N (i+1)) x - X (M.time N i) x) *
    E (Y (M.time N (i+1)) x - Y (M.time N i) x)

omit m in
theorem expand_sum (C E : End) (X Y : ℝ → Ω → ℂ) (M : Mesh T) (N : ℕ) (x : Ω) :
    (∑ p : Bool × Bool, factor p * ↑(probed (part C p.1) (part E p.2) X Y M N x)) =
      bracket C E X Y M N x := by
  simp only [probed,Complex.ofReal_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => expand _ _ _ _

variable (r k m' j l : Fin n) (C E : End)

def density (V : Frame n) :=
  ∑ a, ∑ b, C (affineNoise V r k j a b) * E (affineNoise V r m' l a b)

theorem expand_rate (V : Frame n) :
    (∑ p : Bool × Bool, factor p * ↑(symbol r k m' j l (part C p.1) (part E p.2) V)) =
      density r k m' j l C E V := by
  simp only [symbol,Complex.ofReal_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => expand _ _ _ _

theorem complex_limit (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hi : Inside P U r) (hd : Standard D) (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (bracket C E (coord r k j U) (coord r m' l U) M) atTop
      (fun x => ∫ s in (0:ℝ)..T, density r k m' j l C E (U s x)) := by
  have H := Algebra.combination Finset.univ factor (fun a _ =>
    real_limit r k m' j l (part C a.1) (part E a.2) p hp hi hd ht M)
  refine TendstoInMeasure.congr (fun N => ae_of_all _ fun x => expand_sum _ _ _ _ _ _ _) ?_ H
  filter_upwards [p.paths,hi] with x hx h
  have hc (a : Bool × Bool) : ContinuousOn
      (fun s => factor a * ↑(symbol r k m' j l (part C a.1) (part E a.2) (U s x))) (uIcc 0 T) := by
    rw [uIcc_of_le ht]
    exact continuousOn_const.mul ((symbol_cont r k m' j l _ _ hx h).mono Icc_subset_Ici_self).ofReal
  simp only [← expand_rate r k m' j l C E]
  rw [intervalIntegral.integral_finsetSum (fun a _ => (hc a).intervalIntegrable)]
  simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,timeIntegral]

end FlagAreas.Variation
