module

public import FlagAreas.Girsanov.Log
public import FlagAreas.Change.Transform

/-! Variance and compensator of the predictable shift on upper triangular edges. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Girsanov

open Driver Rotate Polar

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {r : Fin n} {φ : Mat n → ℝ} {K : Coefficients n} {δ : ℝ}



variable {F : Family n} {d : Rates n} {Y : Noise n Ω}

open Change

variable (r : Fin n) (u : Coord n)

def theta : Coefficients n := fun i j V =>
  if i < j then |u j| * (‖V r i‖ / ‖V r j‖) - |u i| * (‖V r j‖ / ‖V r i‖) else 0

def shift (U : ℝ → Ω → Frame n) (t : ℝ) (x : Ω) : Rotate.Vector n :=
  Rotate.row (theta r u) (U t x)

theorem theta_eq (i j : Fin n) (V : Mat n) :
    theta r u i j V = ∑ k, |u k| * edgeLog r k i j V := by
  by_cases h : i < j
  · simp [theta,edgeLog,h,mul_sub,Finset.sum_sub_distrib]
  simp [theta,edgeLog,h]

theorem theta_smooth (i j : Fin n) : Smooth r (theta r u i j) := by
  intro V h
  simp only [show theta r u i j = _ from funext (theta_eq r u i j)]
  exact ContDiffAt.sum fun k _ => contDiffAt_const.mul (edgeLog_smooth r k i j V h)

theorem rate_eq :
    FlagAreas.rate u - Change.off u = ((n:ℝ)-1) * (∑ i, |u i|) +
      Change.off (fun i => |u i|) := by
  simp only [FlagAreas.rate,Change.off,crossTerm,abs_mul,Finset.sum_add_distrib]
  ring

theorem variance (V : Frame n) (hv : InChart V r) :
    Rotate.rate (Driver.off n) (Rotate.row (theta r u) V) =
      Change.diagonal u (weights V r) - Change.off (fun i => |u i|) := by
  let g (i j : Fin n) := (weights V r i / weights V r j) * (u j)^2 - |u j| * |u i|
  have H (i j : Fin n) :
      ((Driver.off n (i,j) : ℝ≥0) : ℝ) * (theta r u i j V)^2 =
        if i < j then g i j + g j i else 0 := by
    by_cases h : i < j
    · simp only [Driver.off,h.ne,ite_false,NNReal.coe_one,one_mul,theta,h,ite_true,g,weights]
      have hi := norm_ne_zero_iff.mpr (hv i)
      have hj := norm_ne_zero_iff.mpr (hv j)
      rw [sub_sq,mul_pow,mul_pow,div_pow,div_pow,sq_abs,sq_abs]
      field_simp
      ring
    simp [theta,h]
  unfold Rotate.rate
  simp only [Rotate.row,Fintype.sum_prod_type,H]
  change pairs (fun i j => g i j + g j i) / 2 = _
  rw [pairs_swap,Change.diagonal,Change.off,← sub_div,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [g,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_div,simplex_erase (weights_sum V r)]


def logWeight (V : Frame n) := ∑ k, |u k| * logRadius r k V

theorem weight_eq (V : Frame n) (hv : InChart V r) :
    Endpoint.radialWeight u (weights V r) = Real.exp (logWeight r u V) := by
  rw [logWeight,Real.exp_sum,Endpoint.radialWeight]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h := norm_pos_iff.mpr (hv k)
  rw [weights,Real.rpow_def_of_pos (by positivity),Real.log_pow,logRadius]
  congr 1
  push_cast
  ring

def martPart (U : ℝ → Ω → Frame n) (t : ℝ) (x : Ω) :=
  logWeight r u (U t x) - logWeight r u (U 0 x) + ((n:ℝ)-1) * (∑ i, |u i|) * t

omit m in
theorem sum_theta (U : ℝ → Ω → Frame n) (Y : Noise n Ω) (M : Mesh T) (N : ℕ) (x : Ω) :
    itoSum (theta r u) U Y M N x = ∑ k, |u k| * itoSum (edgeLog r k) U Y M N x := by
  simp only [itoSum,ito,theta_eq,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_comm]

theorem mart_limit (h : Equations P ℱ r U Y (Driver.off n)) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem horizontalDir P ℱ U) (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (itoSum (theta r u) U Y M) atTop (martPart r u U T) := by
  have H := Driver.sum Finset.univ fun k _ => scalar (log_equation r k h p hp ht M) |u k|
  refine H.congr (fun N => .of_forall fun x => (sum_theta r u U Y M N x).symm) ?_
  filter_upwards with x
  simp only [martPart,logWeight,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

omit [IsProbabilityMeasure P] in
theorem shift_observed (p : ContinuousFrame P ℱ U) : Rotate.Observed ℱ (shift r u U) := by
  intro t ht
  have H (i j : Fin n) : Measurable[ℱ t.toNNReal] (fun x => U t x i j) := by
    simpa only [Real.coe_toNNReal t ht] using p.entry t.toNNReal i j
  let _ := ℱ t.toNNReal
  apply Measurable.of_eval
  intro i
  change Measurable (fun x => theta r u i.1 i.2 (U t x))
  unfold theta
  split_ifs
  · exact (measurable_const.mul ((H r i.1).norm.div (H r i.2).norm)).sub
      (measurable_const.mul ((H r i.2).norm.div (H r i.1).norm))
  exact measurable_const

omit [IsProbabilityMeasure P] in
theorem shift_paths (h : Equations P ℱ r U Y (Driver.off n)) (p : ContinuousFrame P ℱ U) :
    ∀ᵐ x ∂P, ContinuousOn (fun t => shift r u U t x) (Ici 0) := by
  filter_upwards [h.inside,p.paths] with x hx hc
  apply continuousOn_pi.mpr
  intro i t ht
  exact ((theta_smooth r u i.1 i.2 _ ((pivotProduct_ne r _).mpr (hx t ht))).continuousAt
    ).comp_continuousWithinAt (f := fun s => (U s x : Mat n)) ((continuous_subtypeVal.comp_continuousOn hc) t ht)


def compensator (c : Rates n) (R : ℝ → Ω → Rotate.Vector n) (t : ℝ) (x : Ω) :=
  ∫ s in (0:ℝ)..t, Rotate.rate c (R s x)

theorem rate_cont (c : Rates n) : Continuous (Rotate.rate c) := by
  unfold Rotate.rate
  fun_prop

omit [IsProbabilityMeasure P] in
theorem likelihood_exp (h : Equations P ℱ r U Y (Driver.off n)) (p : ContinuousFrame P ℱ U)
    {V : Frame n} (hv : InChart V r) (init : ∀ᵐ x ∂P, U 0 x = V)
    (m : Model P ℱ (massPath (rowPath U r)) 0 u (weights V r)) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → likelihood 0 u (weights V r) (massPath (rowPath U r)) t x =
      Real.exp (martPart r u U t x - compensator (Driver.off n) (shift r u U) t x) := by
  filter_upwards [h.inside,init,m.horizontal_formula,shift_paths r u h p] with x hx h0 hf hc t ht
  have E : (∫ s in (0:ℝ)..t, Change.diagonal u (massPath (rowPath U r) s x)) =
      compensator (Driver.off n) (shift r u U) t x + t * Change.off (fun i => |u i|) := by
    have H : ContinuousOn (fun s => Rotate.rate (Driver.off n) (shift r u U s x)) (Ici 0) := (rate_cont (Driver.off n)).comp_continuousOn hc
    unfold compensator
    rw [show t * Change.off (fun i => |u i|) = ∫ _ in (0:ℝ)..t, Change.off (fun i => |u i|) by
      rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]]
    rw [← intervalIntegral.integral_add
      (H.mono (show Set.uIcc (0:ℝ) t ⊆ Ici 0 by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable intervalIntegrable_const]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    exact (sub_eq_iff_eq_add.mp (variance r u (U s x) (hx s hs.1)).symm)
  rw [hf t ht,E,show massPath (rowPath U r) t x = weights (U t x) r from rfl,
    weight_eq r u _ (hx t ht),weight_eq r u _ hv,← Real.exp_add,← Real.exp_sub,
    martPart,h0,rate_eq]
  congr 1
  ring

end FlagAreas.Girsanov
