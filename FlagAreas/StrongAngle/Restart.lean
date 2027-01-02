module

public import FlagAreas.StrongAngle.Main
public import FlagAreas.TwoPoint.Past

/-! Restart of the coupled stochastic equations on arbitrary past events. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongAngle

open ProbabilityTheory
open SkewProduct (together)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t : ℝ} [IsProbabilityMeasure P] {c : Rates n}

open StrongRadial (History lower)
variable {Γ : Type*} [m' : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 m'} {Y : Noise n Γ} {Z : ℝ → Γ → Coord n}
    {A : ℝ → Ω → State n} {D : ℝ → Γ → State n}

open Strong (future)
open StrongRadial (tail)
open TwoPoint (change)


omit m in
theorem sums_eq (k : Fin n) (X : ℝ → Ω → Coord n) (B : Noise n Ω)
    (ht : 0 ≤ t) (M : Mesh t) (N : ℕ) (x : Ω) :
    sums k M N (pack X B x) =
      ∑ i, ∑ j, Strong.sum (fun s y => coefficient k i j (X s y)) (B i j) M N (M.size N) x := by
  unfold sums Strong.sum
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  simp only [pack,lower,Real.coe_toNNReal _ (M.nonneg ht N _)]
  by_cases h : i < j
  · simp [coefficient,h,h.ne,not_lt_of_ge h.le]
  simp only [h,↓reduceIte]

omit m in
theorem append (a : ℝ≥0) (k : Fin n) (ht : 0 ≤ t) (M : Mesh t) (N : ℕ) (x : Ω) :
    sums k (M.append a.coe_nonneg ht) N (pack X B x) =
      sums k (Mesh.initial a) N (pack X B x) + sums k M N (pack (tail a X) (future a B) x) := by
  rw [sums_eq _ _ _ (add_nonneg a.coe_nonneg ht),sums_eq _ _ _ a.coe_nonneg,sums_eq _ _ _ ht]
  simp only [StrongRadial.append_sum,Finset.sum_add_distrib,tail]
  rfl

theorem Solution.restart (p : Solution P ℱ X B c A) (a : ℝ≥0) :
    Solution P (Normal.later ℱ a) (tail a X) (future a B) c (change a A) := by
  refine ⟨p.radial.restart a,⟨?_,?_,?_⟩⟩
  · intro s
    have H := p.angular.seen (a+s)
    have K := (p.angular.seen a).mono (ℱ.mono (show a ≤ a+s from le_self_add)) le_rfl
    let _ := ℱ (a+s)
    exact H.sub K
  · filter_upwards [p.angular.paths] with x hx
    exact (hx.comp (continuous_const.add continuous_id).continuousOn
      (fun s hs => add_nonneg a.coe_nonneg hs)).sub continuousOn_const
  intro k t ht M
  have H := Driver.sub (p.angular.angular k _ (add_nonneg a.coe_nonneg ht)
    (M.append a.coe_nonneg ht)) (p.angular.angular k a a.coe_nonneg (Mesh.initial a))
  simp only [Function.comp_apply,append,add_sub_cancel_left] at H
  exact H

theorem Solution.condition (p : Solution P ℱ X B c A) {E : Set Ω} (ha : MeasurableSet[ℱ 0] E) :
    Solution (cond P E) ℱ X B c A := by
  refine ⟨p.radial.condition ha,⟨p.angular.seen,cond_absolutelyContinuous.ae_le p.angular.paths,?_⟩⟩
  intro k t ht M
  have H := p.angular.angular k t ht M
  rw [tendstoInMeasure_iff_measureReal_norm] at H ⊢
  intro ε he
  have K := (H ε he).const_mul ((P E)⁻¹).toReal
  rw [mul_zero] at K
  refine squeeze_zero (fun i => measureReal_nonneg) (fun i => ?_) K
  simp only [Measure.real,ProbabilityTheory.cond,smul_apply,smul_eq_mul,ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (measure_ne_top P _) (Measure.restrict_le_self _))
    ENNReal.toReal_nonneg

end FlagAreas.StrongAngle
