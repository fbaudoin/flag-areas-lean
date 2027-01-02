module

public import FlagAreas.Driver.Moments
public import FlagAreas.Stratonovich.Bracket

/-! A quantitative check of the bracket normalization using increments only. -/

open Filter Topology MeasureTheory Set ProbabilityTheory FlagAreas.Area
open scoped NNReal ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Driver

open Berger (gaussFourth)

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {B : Noise n Ω} [IsProbabilityMeasure P]
    {T : ℝ}

def covSum (B : Noise n Ω) (i j : Axes n) (M : Mesh T) (N : ℕ) :=
  ∑ k ∈ Finset.range (M.size N), prodDiff B i j (M.time N k) (M.time N (k+1))

omit m in
theorem covSum_eq (B : Noise n Ω) (i j : Axes n) (M : Mesh T) (N : ℕ) :
    covSum B i j M N = Stratonovich.bracket (B i.1 i.2) (B j.1 j.2) M N := by
  funext x
  rw [covSum,Finset.sum_apply]
  rfl

theorem Brownian.estimate (b : Brownian P ℱ B 1) (ht : 0 ≤ T) (i j : Axes n) (M : Mesh T)
    {N : ℕ} (hN : M.time N (M.size N) = T) {δ : ℝ}
    (hd : ∀ k, k < M.size N → dist (M.time N (k+1)) (M.time N k) < δ) :
    MemLp (covSum B i j M N) 2 P ∧
    (∫ x, covSum B i j M N x ∂P) = (if i = j then T else 0) ∧
    Var[covSum B i j M N; P] ≤ 2 * gaussFourth * δ * T := by
  let Z := fun k => prodDiff B i j (M.time N k) (M.time N (k+1))
  have H (k : ℕ) := b.prod_bound (M.nonneg ht N k) (M.step ht N k) i j
  have K : ∀ k ∈ Finset.range (M.size N), MemLp (Z k) 2 P := fun k _ => (H k).1
  have E (k l : ℕ) (h : k < l) : IndepFun (Z k) (Z l) P :=
    b.prod_indep (M.nonneg ht N k) (M.step ht N k) (M.mono ht N h) (M.step ht N l) i j
  refine ⟨memLp_finsetSum' _ K,?_,?_⟩
  · change (∫ x, (∑ k ∈ Finset.range (M.size N), Z k) x ∂P) = _
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun k hk => (K k hk).integrable (by norm_num))]
    have e (k : ℕ) : (∫ x, Z k x ∂P) = if i = j then M.time N (k+1) - M.time N k else 0 :=
      b.prod_mean (M.nonneg ht N k) (M.step ht N k) i j
    by_cases h : i = j
    · simp only [e,h,ite_true,Finset.sum_range_sub,hN,M.start,sub_zero]
    · simp [e,h]
  · have hp : (↑(Finset.range (M.size N)) : Set ℕ).Pairwise fun k l => IndepFun (Z k) (Z l) P :=
      fun k _ l _ ne => ne.lt_or_gt.elim (E k l) (fun h => (E l k h).symm)
    change Var[∑ k ∈ Finset.range (M.size N), Z k; P] ≤ _
    rw [IndepFun.variance_sum K hp]
    have hn : 0 ≤ gaussFourth := integral_nonneg fun _ => by positivity
    refine (Finset.sum_le_sum (g := fun k =>
      2 * gaussFourth * δ * (M.time N (k+1) - M.time N k)) (fun k hk => ?_)).trans_eq ?_
    · apply (H k).2.trans
      have h := hd k (Finset.mem_range.mp hk)
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (M.step ht N k))] at h
      rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.le (by positivity))
        (sub_nonneg.mpr (M.step ht N k))
    · rw [← Finset.mul_sum,Finset.sum_range_sub,hN,M.start,sub_zero]

theorem Brownian.variance_limit (b : Brownian P ℱ B 1) (ht : 0 ≤ T) (i j : Axes n) (M : Mesh T) :
    Tendsto (fun N => Var[covSum B i j M N; P]) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => .of_forall fun _ => ha.trans_le (variance_nonneg _ _),?_⟩
  intro ε hε
  have H : Tendsto (fun δ : ℝ => 2 * gaussFourth * δ * T) (𝓝[>] 0) (𝓝 0) := by
    have K : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (K.const_mul (2 * gaussFourth)).mul_const T
  have K : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hd,hδ⟩ := (K.and (H.eventually (gt_mem_nhds hε))).exists
  filter_upwards [M.finish,M.fine ht δ hd] with N hN hn
  exact (b.estimate ht i j M hN hn).2.2.trans_lt hδ

theorem Brownian.bracket (b : Brownian P ℱ B 1) (ht : 0 ≤ T) (i j : Axes n) (M : Mesh T) :
    TendstoInMeasure P (Stratonovich.bracket (B i.1 i.2) (B j.1 j.2) M) atTop
      (fun _ => if i = j then T else 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have H := (b.variance_limit ht i j M).div_const (ε^2)
  rw [zero_div] at H
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ H
  filter_upwards [M.finish,M.fine ht 1 one_pos] with N hN hn
  obtain ⟨h,e,_⟩ := b.estimate ht i j M hN hn
  have K := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq h hε)
  rw [ENNReal.toReal_ofReal (by exact div_nonneg (variance_nonneg _ _) (sq_nonneg _)),e] at K
  simp only [Real.norm_eq_abs,← covSum_eq]
  exact K

end FlagAreas.Driver
