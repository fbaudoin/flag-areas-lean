module

public import FlagAreas.Strong.Converse
public import FlagAreas.Girsanov.Variation
public import FlagAreas.TwoPoint.Restart
public import FlagAreas.TwoPoint.Append

/-! Equivariance for random initial frames and restart with the same noise. -/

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

variable {a d R T : ℝ} {V : ℝ → Ω → Frame n}

open scoped FlagAreas.Normal

variable {Z : Ω → Frame n} {D : Directions n}

def move (Z : Ω → Frame n) (U : ℝ → Ω → Frame n) (s : ℝ) (x : Ω) :=
  Z x * U s x

omit [IsProbabilityMeasure P] in
theorem move_cont (p : ContinuousFrame P ℱ U) (hz : Measurable[ℱ 0] Z) :
    ContinuousFrame P ℱ (move Z U) := by
  constructor
  · intro s i j
    have H := (frame_observed p s s.coe_nonneg).measurable
    rw [Real.toNNReal_coe] at H
    let _ := ℱ s
    exact (continuous_subtypeVal.matrix_elem i j).measurable.comp
      ((hz.mono (ℱ.mono bot_le) le_rfl).mul H)
  · intro s hs i j
    have hm : Measurable (U s) := (Normal.entry_embedding n).measurable_comp_iff.mp
      (Measurable.of_eval fun i => Measurable.of_eval fun j => p.negative s hs i j)
    exact (continuous_subtypeVal.matrix_elem i j).measurable.comp
      ((hz.mono (ℱ.le _) le_rfl).mul hm)
  exact p.paths.mono fun x hx => continuousOn_const.mul hx

theorem move_ito (p : Solution P ℱ U B c a) (hz : Measurable[ℱ 0] Z) :
    Ito P (move Z U) B a := by
  intro L t ht M
  have H (i j : Fin n) (s : ℝ) (hs : 0 ≤ s) :
      Measurable (fun x => Driver.field L i j (move Z U s x)) :=
    ((field_smooth L i j).continuous.comp (show Continuous (fun A : Frame n => (A : Mat n)) from continuous_subtypeVal)).measurable.comp
      (Normal.observed (move_cont p.continuous hz) hs)
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun N =>
    (Girsanov.ito_meas p.drivers.adapted H ht M N).aestronglyMeasurable)).mpr
  intro l hl
  obtain ⟨k,hk,h⟩ := ((Algebra.ito_limit p ht M).comp hl.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  filter_upwards [h,p.continuous.paths] with x hx hc
  let J := L.comp (ContinuousLinearMap.mul ℝ (Mat n) (Z x))
  have hg : ContinuousOn (fun s => (U s x : Mat n)) (Set.uIcc (0:ℝ) t) := by
    rw [Set.uIcc_of_le ht]
    exact continuous_subtypeVal.comp_continuousOn (hc.mono Icc_subset_Ici_self)
  have he := J.continuous.continuousAt.tendsto.comp hx
  rw [map_add,map_sub,map_smul,← J.intervalIntegral_comp_comm (hg.intervalIntegrable (μ := volume))] at he
  rw [timeIntegral,intervalIntegral.integral_const_mul,neg_mul,sub_neg_eq_add]
  refine he.congr fun i => ?_
  dsimp only [Function.comp_apply]
  refine (Algebra.expansion J 0 U B M (l (k i)) x).trans ?_
  simp only [sub_zero,one_mul,zero_mul,add_zero,itoSum,Driver.ito,Driver.field,move,
    Submonoid.coe_mul,mul_assoc]
  rfl


omit m in
theorem append (g : Frame n → Frame n → ℝ) (U : ℝ → Ω → Frame n)
    (s : ℝ≥0) (ht : 0 ≤ t) (M : Mesh t) (N : ℕ) (x : Ω) :
    meshSum g U (M.append s.coe_nonneg ht) N x =
    meshSum g U (Mesh.initial s) N x + meshSum g (TwoPoint.tailPath s U) M N x := by
  simp only [meshSum,increments,Mesh.append,Mesh.initial,TwoPoint.tailPath]
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have H := Finset.mem_range.mp hk
    rw [Mesh.stamp_left _ _ _ _ H.le,Mesh.stamp_left _ _ _ _ H]
  apply Finset.sum_congr rfl
  intro k _
  rw [add_assoc (N+1) k 1,Mesh.stamp_right,Mesh.stamp_right]

theorem restart (p : Solution P ℱ U B c a) (hp : MatrixProblem D P ℱ U)
    (hD : ∀ i j, Skew (D i j)) (ha : Correction D a) (s : ℝ≥0) :
    Solution P (Normal.later ℱ s) (TwoPoint.tailPath s U) (future s B) c a := by
  have H := later p.drivers s
  have h : Developed P (Normal.later ℱ s) (TwoPoint.tailPath s U) (future s B) := by
    intro i j
    refine ⟨H.adapted i j,?_⟩
    intro t ht M
    have K := Driver.sub ((p.recover i j).2 _ (add_nonneg s.coe_nonneg ht)
      (M.append s.coe_nonneg ht)) ((p.recover i j).2 _ s.coe_nonneg (Mesh.initial s))
    simp only [append,add_sub_cancel_left] at K
    exact K
  have q := TwoPoint.tail_cont p.continuous s
  exact ⟨q,H,h,h.ito q (TwoPoint.tail_problem p.continuous hp s) hD ha⟩

theorem flow (p : Solution P ℱ U B c a) (hp : MatrixProblem D P ℱ U)
    (hD : ∀ i j, Skew (D i j)) (ha : Correction D a) (s : ℝ≥0)
    (q : Solution P (Normal.later ℱ s) V (future s B) c a) (h : V 0 =ᵐ[P] fun _ => 1) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → U (s+t) x = U s x * V t x := by
  have r := restart p hp hD ha s
  have hz : Measurable[Normal.later ℱ s 0] (U s) := by
    have H := start_meas r.continuous
    simpa only [TwoPoint.tailPath,add_zero] using H
  refine pathwise r.continuous (move_cont q.continuous hz) r.drivers r.equation (move_ito q hz) ?_
  filter_upwards [h] with x hx
  simp [hx]

end FlagAreas.Strong
