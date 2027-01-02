module

public import FlagAreas.StrongRadial.Main
public import FlagAreas.Strong.Future
public import FlagAreas.TwoPoint.Append

/-! Restarting the radial equation on past events. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongRadial

open ProbabilityTheory
open SkewProduct (together)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t : ℝ} [IsProbabilityMeasure P] {c : Rates n}

variable {A : Set Ω}
open Strong (future)


def tail (a : ℝ≥0) (X : ℝ → Ω → Coord n) (s : ℝ) := X (a+s)

omit m in
theorem append_sum (a : ℝ≥0) (H W : ℝ → Ω → ℝ) (ht : 0 ≤ t) (M : Mesh t) (N : ℕ) (x : Ω) :
    Strong.sum H W (M.append a.coe_nonneg ht) N ((M.append a.coe_nonneg ht).size N) x =
      Strong.sum H W (Mesh.initial a) N ((Mesh.initial a).size N) x +
      Strong.sum (fun s => H (a+s)) (fun s x => W (a+s) x - W a x) M N (M.size N) x := by
  simp only [Strong.sum,Mesh.append,Mesh.initial]
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have Hk := Finset.mem_range.mp hk
    rw [Mesh.stamp_left _ _ _ _ Hk.le,Mesh.stamp_left _ _ _ _ Hk]
  apply Finset.sum_congr rfl
  intro k _
  rw [add_assoc (N+1) k 1,Mesh.stamp_right,Mesh.stamp_right,sub_sub_sub_cancel_right]

omit m in
theorem append_update (a : ℝ≥0) (k : Fin n) (ht : 0 ≤ t) (M : Mesh t) (N : ℕ) (x : Ω) :
    update X B k (M.append a.coe_nonneg ht) N x =
      update X B k (Mesh.initial a) N x + update (tail a X) (future a B) k M N x := by
  unfold update
  simp only [append_sum,Finset.sum_add_distrib]
  rw [add_add_add_comm]
  apply congrArg₂ (· + ·) rfl
  simp only [left,Mesh.append,Mesh.initial,tail]
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro l hl
    have H := Finset.mem_range.mp hl
    rw [Mesh.stamp_left _ _ _ _ H.le,Mesh.stamp_left _ _ _ _ H]
  apply Finset.sum_congr rfl
  intro l _
  rw [add_assoc (N+1) l 1,Mesh.stamp_right,Mesh.stamp_right,add_sub_add_left_eq_sub]

theorem Solution.restart (p : Solution P ℱ X B c) (a : ℝ≥0) :
    Solution P (Normal.later ℱ a) (tail a X) (future a B) c := by
  refine ⟨Strong.later p.brownian a,?_,fun _ ht => p.box _ (add_nonneg a.coe_nonneg ht),?_,?_⟩
  · intro s hs
    have H := p.seen _ (add_nonneg a.coe_nonneg hs)
    rw [Real.toNNReal_add a.coe_nonneg hs,Real.toNNReal_coe] at H
    exact H
  · filter_upwards [p.paths] with x hx
    exact ⟨hx.1.comp (continuous_const.add continuous_id).continuousOn
      (fun s hs => add_nonneg a.coe_nonneg hs),fun s hs => hx.2 _ (add_nonneg a.coe_nonneg hs)⟩
  intro k t ht M
  have H := Driver.sub (p.equation k _ (add_nonneg a.coe_nonneg ht) (M.append a.coe_nonneg ht))
    (p.equation k a a.coe_nonneg (Mesh.initial a))
  simp only [append_update,add_sub_cancel_left,sub_sub_sub_cancel_right] at H
  simpa only [tail,add_zero] using H

theorem Solution.condition (p : Solution P ℱ X B c) (ha : MeasurableSet[ℱ 0] A) :
    Solution (cond P A) ℱ X B c := by
  refine ⟨Strong.condition p.brownian ha,p.seen,p.box,cond_absolutelyContinuous.ae_le p.paths,?_⟩
  intro k t ht M
  have H := p.equation k t ht M
  rw [tendstoInMeasure_iff_measureReal_norm] at H ⊢
  intro ε he
  have K := (H ε he).const_mul ((P A)⁻¹).toReal
  rw [mul_zero] at K
  refine squeeze_zero (fun i => measureReal_nonneg) (fun i => ?_) K
  simp only [Measure.real,ProbabilityTheory.cond,smul_apply,smul_eq_mul,ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (measure_ne_top P _) (Measure.restrict_le_self _))
    ENNReal.toReal_nonneg


variable {Γ : Type*} [m' : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 m'} {Y : Noise n Γ} {Z : ℝ → Γ → Coord n}

theorem Solution.law (p : Solution P ℱ X B c) (q : Solution Q 𝒢 Z Y c)
    (init : Q.map (Z 0) = P.map (X 0)) :
    Q.map (fun x (t : ℝ≥0) => Z t x) = P.map (fun x (t : ℝ≥0) => X t x) := by
  obtain ⟨V,h,hv,e⟩ := on_space p q.initial_meas q.brownian init
  have K := pathwise h q hv (fun _ _ _ _ _ => EventuallyEq.rfl)
  refine Eq.trans (Measure.map_congr ?_) e
  filter_upwards [K] with x hx
  exact funext fun t => (hx t t.coe_nonneg).symm

theorem Solution.marginal (p : Solution P ℱ X B c) (q : Solution Q 𝒢 Z Y c)
    (init : Q.map (Z 0) = P.map (X 0)) (ht : 0 ≤ t) :
    Q.map (Z t) = P.map (X t) := by
  have hm : Measurable (fun z : ℝ≥0 → Coord n => z ⟨t,ht⟩) := measurable_pi_apply _
  have h := congrArg (Measure.map (fun z : ℝ≥0 → Coord n => z ⟨t,ht⟩)) (p.law q init)
  rw [Measure.map_map hm (Measurable.of_eval (f := fun x (a : ℝ≥0) => Z a x) fun a =>
      (q.seen _ a.coe_nonneg).mono (𝒢.le _) le_rfl),
    Measure.map_map hm (Measurable.of_eval (f := fun x (a : ℝ≥0) => X a x) fun a =>
      (p.seen _ a.coe_nonneg).mono (ℱ.le _) le_rfl)] at h
  exact h

end FlagAreas.StrongRadial
