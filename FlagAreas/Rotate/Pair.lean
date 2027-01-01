module

public import FlagAreas.Rotate.Freeze

/-! Locally smooth two-point integrands, with possible singularities in the left frame. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Rotate

open Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {r : Fin n} {φ : Mat n → ℝ} {K : Coefficients n} {δ : ℝ}


structure LocalPair (r : Fin n) (f : Mat n × Mat n → ℝ) : Prop where
  smooth : ∀ z, pivotProduct r z.1 ≠ 0 → ContDiffAt ℝ 2 f z
  outside : ∀ z, pivotProduct r z.1 = 0 → f z = 0
  diag : ∀ V : Frame n, f (V,V) = 0

def trim (r : Fin n) (f : Mat n × Mat n → ℝ) (k : ℕ) :=
  Driver.weighted (mask r (scale_pos k)) f

theorem LocalPair.trim_smooth (h : LocalPair r f) (k : ℕ) : ContDiff ℝ 2 (trim r f k) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hv : pivotProduct r z.1 = 0
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have H := ((pivotProduct_smooth r).continuous.comp
      (continuous_fst (Y := Mat n))).tendsto z
    simp only [Function.comp_apply,hv] at H
    filter_upwards [H.eventually (cutoff _ (scale_pos k)).eventuallyEq_one] with W hw
    simp [trim,Driver.weighted,mask,Function.comp_apply] at hw ⊢
    rw [hw]; simp
  exact ((mask_smooth r (scale_pos k)).comp contDiff_fst).contDiffAt.mul (h.smooth z hv)

theorem scale_zero : Tendsto scale atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

theorem LocalPair.eventually (h : LocalPair r f) (z : Mat n × Mat n) :
    ∀ᶠ k in atTop, trim r f k z = f z := by
  by_cases hz : pivotProduct r z.1 = 0
  · simp [trim,Driver.weighted,h.outside z hz]
  filter_upwards [scale_zero.eventually (gt_mem_nhds (norm_pos_iff.mpr hz))] with k hk
  simp [trim,Driver.weighted,mask_one (scale_pos k) (le_of_lt hk)]

omit [IsProbabilityMeasure P] in
theorem LocalPair.meas (h : LocalPair r f) (p : ContinuousFrame P ℱ U)
    (ht : 0 ≤ T) (M : Mesh T) (N : ℕ) :
    Measurable[ℱ T.toNNReal] (meshSum (view f) U M N) := by
  have H (j : ℕ) (hj : j ≤ M.size N) :
      StronglyMeasurable[ℱ T.toNNReal] (U (M.time N j)) :=
    (frame_observed p _ (M.nonneg ht _ _)).mono (ℱ.mono (Real.toNNReal_mono (M.mem ht hj).2))
  let _ := ℱ T.toNNReal
  apply Finset.measurable_fun_sum
  intro j hj
  apply measurable_of_tendsto_metrizable' atTop (fun k =>
    ((view_cont (h.trim_smooth k)).comp_stronglyMeasurable
      ((H j (Finset.mem_range.mp hj).le).prodMk (H (j+1) (Finset.mem_range.mp hj)))).measurable)
  apply tendsto_pi_nhds.mpr
  intro x
  exact tendsto_const_nhds.congr' ((h.eventually _).mono fun _ he => he.symm)

omit m in
theorem trim_sum (M : Mesh T) (N : ℕ) {k : ℕ} {x : Ω} (hx : x ∈ Safe r U M k) :
    meshSum (view (trim r f k)) U M N x = meshSum (view f) U M N x := by
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [increments,view,trim,Driver.weighted,mask_one (scale_pos k) (hx N j (Finset.mem_range.mp hj).le)]


theorem compare {Y W : ℕ → Ω → ℝ} {Y' W' : ℕ → ℕ → Ω → ℝ}
    (p : ContinuousFrame P ℱ U) (hi : Inside P U r) (ht : 0 ≤ T) (M L : Mesh T)
    (h : ∀ k, Close P (Y' k) (W' k))
    (hy : ∀ k N, ∀ x ∈ Safe r U M k, Y' k N x = Y N x)
    (hw : ∀ k N, ∀ x ∈ Safe r U L k, W' k N x = W N x) : Close P Y W := by
  intro ε hε
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ =>
    h.trans_le measureReal_nonneg, ?_⟩
  intro η hη
  have H := (safe_prob p hi ht M).add (safe_prob p hi ht L)
  rw [zero_add] at H
  obtain ⟨k,hk⟩ := (H.eventually (gt_mem_nhds (half_pos hη))).exists
  filter_upwards [(h k ε hε).eventually (gt_mem_nhds (half_pos hη))] with N hn
  have he := add_lt_add ((measureReal_union_le _ _).trans_lt hk) hn
  rw [add_halves] at he
  refine lt_of_le_of_lt ((measureReal_mono ?_).trans (measureReal_union_le _ _)) he
  intro x hx
  by_cases hm : x ∈ Safe r U M k
  · by_cases hl : x ∈ Safe r U L k
    · right
      change ε ≤ ‖Y' k N x - W' k N x‖
      rw [hy k N x hm,hw k N x hl]
      exact hx
    exact .inl (.inr hl)
  exact .inl (.inl hm)

theorem LocalPair.close (h : LocalPair r f) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hi : Inside P U r) (ht : 0 ≤ T) (M L : Mesh T) :
    Close P (meshSum (view f) U M) (meshSum (view f) U L) :=
  compare p hi ht M L (fun k => matrix_close (h.trim_smooth k)
    (fun V => by simp [trim,Driver.weighted,h.diag]) p hp ht M L)
    (fun _ N _ hx => trim_sum M N hx) (fun _ N _ hx => trim_sum L N hx)


theorem LocalPair.exists_integral (h : LocalPair r f) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hi : Inside P U r) :
    ∃ X, Integral P ℱ U f X := by
  have H (t : ℝ) : ∃ b : Ω → ℝ, 0 ≤ t → Measurable[ℱ t.toNNReal] b ∧
      ∀ M : Mesh t, TendstoInMeasure P (meshSum (view f) U M) atTop b := by
    by_cases ht : 0 ≤ t
    · let M := Mesh.uniform t
      have hs : Stable P (meshSum (view f) U M) :=
        fun _ _ ha hb => h.close p hp hi ht (M.reindex ha) (M.reindex hb)
      obtain ⟨b,hb⟩ := hs.exists_limit (fun N => (h.meas p ht M N).mono (ℱ.le _) le_rfl)
      obtain ⟨k,_,hk⟩ := hb.exists_seq_tendsto_ae
      let g (i : ℕ) := meshSum (view f) U M (k i)
      refine ⟨fun x => limsup (fun i => g i x) atTop,fun _ => ⟨?_,fun L => ?_⟩⟩
      · exact Measurable.limsup (fun i => h.meas p ht M (k i))
      exact near (h.close p hp hi ht L M) (hb.congr_right (hk.mono fun _ h => h.limsup_eq.symm))
    exact ⟨0,fun h => (ht h).elim⟩
  choose X hX using H
  exact ⟨X,fun t ht => (hX t ht).1,fun t ht => (hX t ht).2⟩

omit [IsProbabilityMeasure P] in
theorem path_safe (p : ContinuousFrame P ℱ U) (hi : Inside P U r) (ht : 0 ≤ T) :
    ∀ᵐ x ∂P, ∀ᶠ k in atTop, ∀ t ∈ Icc 0 T, scale k ≤ ‖pivotProduct r (U t x)‖ := by
  filter_upwards [p.paths,hi] with x hx h'
  have hc : ContinuousOn (fun s => ‖pivotProduct r (U s x)‖) (Icc 0 T) :=
    (((pivotProduct_smooth r).continuous.comp continuous_subtypeVal).comp_continuousOn
      (hx.mono Icc_subset_Ici_self)).norm
  obtain ⟨t,ht',hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht) hc
  have hz : pivotProduct r (U t x) ≠ 0 := (pivotProduct_ne r _).mpr (h' t ht'.1)
  filter_upwards [scale_zero.eventually (gt_mem_nhds (norm_pos_iff.mpr hz))] with k hk u hu
  exact le_trans (le_of_lt hk) (hmin hu)

end FlagAreas.Rotate
