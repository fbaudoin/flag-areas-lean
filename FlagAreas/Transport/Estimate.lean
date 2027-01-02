module

public import FlagAreas.Transport.Energy

/-! Estimating the error between the connection step and the local phase. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Transport

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

open FlagAreas.Normal
variable {B : Driver.Noise n Ω}

theorem arg_bound {z : ℂ} {ε : ℝ} (hz : ‖z‖ ≤ 1) (ha : |z.arg| ≤ 1)
    (hε : |z.arg| ≤ ε) (hs : |Real.sin z.arg| ≤ ε) :
    |z.arg - z.im| ≤ 2*ε*(1-z.re) := by
  let a := z.arg
  have he : 0 ≤ ε := (abs_nonneg _).trans hε
  have hk : |a - Real.sin a| ≤ ε * (2*(1-Real.cos a)) := by
    rw [abs_sub_comm]
    apply (Real.abs_sin_sub_le_abs_sin_pow_three ha).trans
    rw [pow_succ',sq_abs]
    exact mul_le_mul hs (by nlinarith [Real.sin_sq_add_cos_sq a, sq_nonneg (1-Real.cos a)])
      (sq_nonneg _) he
  rw [← Complex.norm_mul_sin_arg,← Complex.norm_mul_cos_arg]
  change |a - ‖z‖ * Real.sin a| ≤ 2 * ε * (1 - ‖z‖ * Real.cos a)
  rw [show a - ‖z‖ * Real.sin a = (1-‖z‖)*a + ‖z‖*(a-Real.sin a) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hz),abs_of_nonneg (norm_nonneg _)]
  have e := mul_le_mul_of_nonneg_left hε (sub_nonneg.mpr hz)
  have f := mul_le_mul_of_nonneg_left hk (norm_nonneg z)
  unfold a at *
  nlinarith [mul_nonneg he (sub_nonneg.mpr hz)]

theorem defect_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z : ℂ in 𝓝 1, ‖z‖ ≤ 1 → |kernel 0 (z,z) - z.im| ≤ 2*ε*(1-z.re) := by
  have H := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto
  rw [Complex.arg_one] at H
  have K := (Real.continuous_sin.tendsto 0).comp H
  rw [Real.sin_zero] at K
  filter_upwards [local_eq,H.abs.eventually (gt_mem_nhds (by simpa using he : |(0:ℝ)| < ε)),
    H.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1)),
    K.abs.eventually (gt_mem_nhds (by simpa using he : |(0:ℝ)| < ε))] with z h hε ha hs hz
  rw [h.2,Complex.log_im]
  exact arg_bound hz ha.le hε.le hs.le


omit m in
theorem sum_bound (ht : 0 ≤ T) (M : Mesh T) {x : Ω}
    (hp : ContinuousOn (fun s => U s x) (Ici 0)) (j : Fin n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, |meshSum (view (localAngle j)) U M N x - meshSum (Bundle.step 0 j) U M N x|
      ≤ 2*ε*meshSum (view (energy j)) U M N x := by
  filter_upwards [fine_overlap _ ht M (hp.mono Icc_subset_Ici_self) j (defect_small he)]
    with N hn
  unfold meshSum
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun k hk => ?_
  have hs (V W : Frame n) : Bundle.step 0 j V W = (overlap V W j).im := by
    simp only [Bundle.step,zero_mul,add_zero,sub_zero,one_mul,map_sub,
      Pi.sub_apply,Bundle.self]
    rfl
  unfold increments
  rw [hs]
  exact hn k (Finset.mem_range.mp hk) (overlap_norm _ _ _)

omit m in
theorem defect_limit (ht : 0 ≤ T) (M : Mesh T) {x : Ω}
    (hp : ContinuousOn (fun s => U s x) (Ici 0)) (j : Fin n)
    {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) {E : ℝ}
    (h : Tendsto (fun k => meshSum (view (energy j)) U M (a k) x) atTop (𝓝 E)) :
    Tendsto (fun k => meshSum (view (localAngle j)) U M (a k) x -
      meshSum (Bundle.step 0 j) U M (a k) x) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let C := |E|+1
  have hc : 0 < C := by unfold C; positivity
  let δ := ε / (2*C)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [ha.eventually (sum_bound ht M hp j hd),
    h.eventually (gt_mem_nhds (show E < C by unfold C; linarith [le_abs_self E]))]
    with k hk hb
  rw [Real.dist_eq,sub_zero]
  apply hk.trans_lt
  calc
    _ < 2 * δ * C := mul_lt_mul_of_pos_left hb (by positivity)
    _ = ε := by unfold δ; field_simp

end FlagAreas.Transport
