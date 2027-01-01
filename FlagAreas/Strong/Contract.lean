module

public import FlagAreas.Strong.Bounds
public import FlagAreas.Algebra.Matrix

/-! A contraction for matrix Itô sums tested against arbitrary real linear forms. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Strong

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {B : Noise n Ω}
    {s t : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P]
    {c : Rates n}

open ProbabilityTheory

scoped instance probeGroup : SeminormedAddCommGroup (Mat n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
scoped instance probeSpace : NormedSpace ℝ (Mat n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
scoped instance endGroup : SeminormedAddCommGroup (Mat n →L[ℝ] Mat n) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
variable {a d R T : ℝ} {V : ℝ → Ω → Frame n}

abbrev Probe (n : ℕ) := Mat n →L[ℝ] ℝ
abbrev Data (n : ℕ) (Ω : Type*) := Probe n → ℝ → Ω → ℝ

def right (i j : Fin n) : Mat n →L[ℝ] Mat n :=
  (ContinuousLinearMap.mul ℝ (Mat n)).flip (direction i j)

def budget (c : Rates n) (a T : ℝ) :=
  ((n : ℝ) * ∑ i : Fin n, ((n : ℝ) * ∑ j : Fin n, ‖right i j‖^2 * (c (i,j) : ℝ))) + T * a^2

theorem budget_nonneg (c : Rates n) (a : ℝ) (hT : 0 ≤ T) : 0 ≤ budget c a T := by
  unfold budget
  positivity

def update (Q : Data n Ω) (B : Noise n Ω) (a : ℝ) (L : Probe n) (M : Mesh t)
    (N : ℕ) (x : Ω) :=
  (∑ i, ∑ j, sum (Q (L.comp (right i j))) (B i j) M N (M.size N) x) +
    left (fun s => Q ((-a) • L) s x) M N

def Estimate (P : Measure Ω) (Q : Data n Ω) (T d R : ℝ) :=
  ∀ (L : Probe n) s, s ∈ Icc 0 T → Bound P (Q L s) (R * ‖L‖^2 * Real.exp (d*s))

theorem contract (b : Brownian P ℱ B c) (hR : 0 ≤ R) (hd : 0 < d)
    (hd' : 4 * budget c a T ≤ d) {Q : Data n Ω}
    (hm : ∀ L s, s ∈ Icc 0 T → Measurable[ℱ s.toNNReal] (Q L s))
    (h : Estimate P Q T d R) (L : Probe n) (ht : t ∈ Icc 0 T) (M : Mesh t) (N : ℕ) :
    Bound P (update Q B a L M N) (R / 2 * ‖L‖^2 * Real.exp (d*t)) := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have H (i j : Fin n) : Bound P (sum (Q (L.comp (right i j))) (B i j) M N (M.size N))
      ((‖right i j‖^2 * (c (i,j) : ℝ)) * (R * ‖L‖^2 * (Real.exp (d*t) / d))) := by
    refine (noise_bound b hd ht.1 (R := R * ‖L.comp (right i j)‖^2) (by positivity)
      (fun s hs => hm _ _ (sub hs)) (fun s hs => h _ _ (sub hs)) i j M N).mono ?_
    have e := L.opNorm_comp_le (right i j)
    calc
      _ ≤ R * (‖L‖ * ‖right i j‖)^2 * (c (i,j) : ℝ) * (Real.exp (d*t) / d) := by gcongr; exact e
      _ = _ := by ring
  have K := drift_bound hd ht.1 ht.2 (R := R * ‖(-a) • L‖^2) (by positivity)
    (H := Q ((-a) • L)) (fun s hs => h _ _ (sub hs)) M N
  refine ((family (fun i => family (H i))).add K).mono ?_
  simp_rw [← Finset.sum_mul,← mul_assoc (n : ℝ),← Finset.sum_mul]
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,neg_sq]
  calc
    _ = (4 * budget c a T / d) * (R / 2 * ‖L‖^2 * Real.exp (d*t)) := by
      unfold budget
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hd).mpr hd')


def obs (U : ℝ → Ω → Frame n) : Data n Ω := fun L s x => L (U s x)

omit [IsProbabilityMeasure P] in
theorem observed (p : ContinuousFrame P ℱ U) (L : Probe n) (ht : 0 ≤ t) :
    Measurable[ℱ t.toNNReal] (obs U L t) :=
  ((L.continuous.comp continuous_subtypeVal).comp_stronglyMeasurable
    (frame_observed p t ht)).measurable

theorem updates (p : ContinuousFrame P ℱ U) (h : Ito P U B a)
    (L : Probe n) (ht : 0 ≤ t) (M : Mesh t) :
    TendstoInMeasure P (update (obs U) B a L M) atTop
      (fun x => obs U L t x - obs U L 0 x) := by
  have H := Driver.add (h L t ht M) (drift_limit p (g := fun W => -a * L W)
    (continuous_const.mul (L.continuous.comp continuous_subtypeVal)) ht M)
  simp only [sub_add_cancel] at H
  refine TendstoInMeasure.congr' ?_ (EventuallyEq.rfl) H
  refine Eventually.of_forall fun N => ae_of_all _ fun x => ?_
  unfold update
  refine congrArg (fun y => itoSum (Driver.field L) U B M N x + y) ?_
  unfold left
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [shift_eval le_rfl (M.nonneg ht N i),add_zero]
  rfl

omit m in
theorem difference (Q Z : Data n Ω) (B : Noise n Ω) (a : ℝ) (L : Probe n) (M : Mesh t) :
    update (Q - Z) B a L M = fun N x => update Q B a L M N x - update Z B a L M N x := by
  funext N x
  simp only [update,sum,left,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  ring

end FlagAreas.Strong
