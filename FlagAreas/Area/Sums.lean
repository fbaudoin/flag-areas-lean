module

public import FlagAreas.Area.Horizontal

/-! Weighted endpoint stochastic area sums in the affine chart of §4.1.
The pivot row is omitted from the one-form. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry FlagAreas.Patching
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Area

variable {n : ℕ}

def leftStep (r j : Fin n) (Z W : Mat n) : ℝ :=
  -(∑ i ∈ Finset.univ.erase r, conj (Z i j) * (W i j - Z i j)).im /
    (1 + ∑ i ∈ Finset.univ.erase r, ‖Z i j‖ ^ 2)

theorem overlap_chart (V W : Frame n) (r j : Fin n) (hv : InChart V r) (hw : InChart W r) :
    (↑(weights V r j) : ℂ) * ∑ i, conj (chart V r i j) * chart W r i j =
      overlap V W j / (W r j / V r j) := by
  have he : (↑(weights V r j) : ℂ) = V r j * conj (V r j) := mass_cast _ _
  rw [he, Finset.mul_sum, overlap, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [chart, Matrix.of_apply, map_div₀]
  have hv' := hv j
  have hw' := hw j
  have hc : conj (V r j) ≠ 0 := by simpa using hv'
  field_simp

theorem leftStep_eq (V W : Frame n) (r j : Fin n) (hv : InChart V r) (hw : InChart W r) :
    leftStep r j (chart V r) (chart W r) = -(overlap V W j / (W r j / V r j)).im := by
  have H := congrArg Complex.im (overlap_chart V W r j hv hw)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r), pivot V r hv, pivot W r hw,
    map_one, one_mul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, add_im, one_im, add_zero, weight_radius V r hv j] at H
  rw [leftStep, ← H]
  have he (z : ℂ) : (conj z * z).im = 0 := by rw [mul_comm, Complex.mul_conj, ofReal_im]
  simp only [mul_sub, im_sum, sub_im, he, sub_zero, radiusSq]
  ring

theorem overlap_reverse (V W : Frame n) (j : Fin n) :
    overlap W V j = conj (overlap V W j) := by
  simp [overlap, mul_comm]

variable {Ω : Type*} (a : ℝ)

/-- The backward left step carries the opposite increment, hence the minus sign.
At a = 1/2 this is the trapezoidal rule for the one-form. -/
def endpointStep (r j : Fin n) (Z W : Mat n) : ℝ :=
  (1-a) * leftStep r j Z W - a * leftStep r j W Z

theorem endpointStep_eq (V W : Frame n) (r j : Fin n) (hv : InChart V r) (hw : InChart W r) :
    (Complex.log (W r j / V r j)).im - endpointStep a r j (chart V r) (chart W r) =
    raw a (overlap V W j, W r j / V r j) := by
  rw [endpointStep, leftStep_eq V W r j hv hw, leftStep_eq W V r j hw hv, overlap_reverse V W,
    div_eq_mul_inv (conj _), inv_div]
  unfold raw
  dsimp
  ring

def endpointSum (r j : Fin n) (Z : ℝ → Ω → Mat n) (T : ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range N, endpointStep a r j (Z (grid T N k) ω) (Z (grid T N (k+1)) ω)

def chartSum (r j : Fin n) (Z : ℝ → Ω → Mat n) := endpointSum 0 r j Z

def affine (U : ℝ → Ω → Frame n) (r : Fin n) (t : ℝ) (ω : Ω) : Mat n :=
  chart (U t ω) r

theorem endpointSum_measurable [MeasurableSpace Ω] (r j : Fin n) {Z : ℝ → Ω → Mat n}
    (hm : ∀ t i l, Measurable fun ω => Z t ω i l) (T : ℝ) (N : ℕ) :
    Measurable (endpointSum a r j Z T N) := by
  unfold endpointSum endpointStep leftStep
  fun_prop

theorem endpointSum_congr {Z W : ℝ → Ω → Mat n} {T : ℝ} (ht : 0 ≤ T) (r j : Fin n)
    (N : ℕ) (ω : Ω) (h : ∀ t ∈ Icc 0 T, Z t ω = W t ω) :
    endpointSum a r j Z T N ω = endpointSum a r j W T N ω := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have h' := Finset.mem_range.mp hk
  rw [h _ (grid_mem ht h'.le), h _ (grid_mem ht (Nat.succ_le_of_lt h'))]

theorem mesh_kernel {U : ℝ → Ω → Frame n} (r j : Fin n) (ω : Ω) {T : ℝ} (ht : 0 ≤ T)
    (hp : ContinuousOn (fun s => U s ω) (Icc 0 T))
    (hn : ∀ t ∈ Icc 0 T, InChart (U t ω) r) :
    ∀ᶠ N in atTop, ∀ k, k < N →
      let V := U (grid T N k) ω
      let W := U (grid T N (k+1)) ω
      kernel a (overlap V W j, W r j / V r j) = raw a (overlap V W j, W r j / V r j) := by
  let f (z : ℝ × ℝ) : ℂ × ℂ :=
    (overlap (U z.1 ω) (U z.2 ω) j, U z.2 ω r j / U z.1 ω r j)
  let K := Icc 0 T
  have hv : ContinuousOn (fun t => (U t ω : Mat n)) K := continuous_subtypeVal.comp_continuousOn hp
  have he : ContinuousOn (fun t => U t ω r j) K :=
    ((show Continuous (fun M : Mat n => M r j) by fun_prop).comp_continuousOn hv)
  have hc : ContinuousOn f (K ×ˢ K) :=
    ((overlap_smooth j).continuous.comp_continuousOn (hv.prodMap hv)).prodMk
      ((he.comp (continuous_snd.continuousOn (s := K ×ˢ K)) (fun _ h => h.2)).div
        (he.comp (continuous_fst.continuousOn (s := K ×ˢ K)) (fun _ h => h.1)) (fun _ h => hn _ h.1 j))
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp (kernel_local a)
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc) ε hε
  have H : Tendsto (fun N : ℕ => T / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [H.eventually (gt_mem_nhds hd)] with N hN
  intro k hk
  have h₀ := grid_mem ht hk.le
  have h₁ := grid_mem ht (Nat.succ_le_of_lt hk)
  have hd' := hu _ (show (grid T N k,grid T N (k+1)) ∈ K ×ˢ K from ⟨h₀,h₁⟩)
    _ (show (grid T N k,grid T N k) ∈ K ×ˢ K from ⟨h₀,h₀⟩)
    (by simpa [Prod.dist_eq, grid_dist ht, div_nonneg ht (Nat.cast_nonneg N)] using hN)
  have hf : f (grid T N k,grid T N k) = (1,1) := by
    simp [f, div_self (hn _ h₀ j)]
  rw [hf] at hd'
  exact h hd'

def scale (k : ℕ) : ℝ := 1 / (↑(k+1 : ℕ) : ℝ)

theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

theorem mesh_agree {U : ℝ → Ω → Frame n} (r j : Fin n) (ω : Ω) {T : ℝ} (ht : 0 ≤ T)
    (hp : ContinuousOn (fun s => U s ω) (Ici 0))
    (hn : ∀ t, 0 ≤ t → InChart (U t ω) r) :
    ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      meshSum (view (error a r j (scale k) (scale_pos k))) U T N ω =
        wind (rowPath U r) T ω j - endpointSum a r j (affine U r) T N ω := by
  let z (s : ℝ) := U s ω r j
  have hc : ContinuousOn z (Ici 0) :=
    (show Continuous (fun M : Mat n => M r j) by fun_prop).comp_continuousOn
      (continuous_subtypeVal.comp_continuousOn hp)
  obtain ⟨L,hL,_,he⟩ := log_lift hc (fun t h => hn t h j)
  have he' : ∀ s ∈ Icc 0 T, cexp (L s) = z s := fun s h => he s h.1
  obtain ⟨t,ht',hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht)
    (hc.norm.mono Icc_subset_Ici_self)
  have hs : Tendsto scale atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  filter_upwards [hs.eventually (gt_mem_nhds (norm_pos_iff.mpr (hn t ht'.1 j)))] with k hk
  filter_upwards [mesh_kernel a r j ω ht (hp.mono Icc_subset_Ici_self) (fun s h => hn s h.1),
    meshAngle_eventually ht hL.continuousOn he'] with N hN hA
  change _ = increment z (max T 0) - _
  rw [max_eq_left ht, increment_eq ht hL.continuousOn he', ← hA, meshAngle, endpointSum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have h₀ := grid_mem ht hi'.le
  have h₁ := grid_mem ht (Nat.succ_le_of_lt hi')
  have hz : cutoff (scale k) (scale_pos k) (z (grid T N i)) = 0 := by
    by_contra h
    change z (grid T N i) ∈ Function.support (cutoff (scale k) (scale_pos k)) at h
    rw [ContDiffBump.support_eq, Metric.mem_ball, dist_zero_right] at h
    exact (not_lt.mpr (le_trans (le_of_lt hk) (hmin h₀))) h
  simp only [increments, sample, view, error, affine]
  dsimp [z] at hz ⊢
  rw [hz, sub_zero, one_mul, hN i hi', endpointStep_eq _ _ _ _ _ (hn _ h₀.1) (hn _ h₁.1)]

end FlagAreas.Area
