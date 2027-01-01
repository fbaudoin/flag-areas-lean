module

public import FlagAreas.Driver.Matrix
public import FlagAreas.Geometry.AffineExtension

/-! Localizing integrands by the pivot product, uniformly along a sequence of meshes. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {r : Fin n} {φ : Mat n → ℝ} {K : Coefficients n} {δ : ℝ}

def Inside (P : Measure Ω) (U : ℝ → Ω → Frame n) (r : Fin n) :=
  ∀ᵐ x ∂P, ∀ t, 0 ≤ t → InChart (U t x) r

def Smooth (r : Fin n) (φ : Mat n → ℝ) :=
  ∀ V, pivotProduct r V ≠ 0 → ContDiffAt ℝ 2 φ V

def mask (r : Fin n) {δ : ℝ} (hd : 0 < δ) (V : Mat n) :=
  1 - cutoff δ hd (pivotProduct r V)

theorem mask_one (hd : 0 < δ) {V : Mat n} (hv : δ ≤ ‖pivotProduct r V‖) :
    mask r hd V = 1 := by
  have H := (cutoff δ hd).zero_of_le_dist (x := pivotProduct r V) (by rwa [dist_zero_right])
  simp [mask,H]

theorem mask_large (hd : 0 < δ) {V : Mat n} (h : mask r hd V ≠ 0) :
    δ/2 < ‖pivotProduct r V‖ := by
  by_contra! h'
  have H := (cutoff δ hd).one_of_mem_closedBall (x := pivotProduct r V)
    (by rwa [Metric.mem_closedBall,dist_zero_right])
  exact h (by simp [mask,H])

theorem mask_smooth (r : Fin n) (hd : 0 < δ) : ContDiff ℝ 2 (mask r hd) :=
  contDiff_const.sub ((cutoff δ hd).contDiff.comp (pivotProduct_smooth r))

def truncate (r : Fin n) {δ : ℝ} (hd : 0 < δ) (φ : Mat n → ℝ) (V : Mat n) :=
  mask r hd V * φ V

theorem Smooth.truncate (h : Smooth r φ) (hd : 0 < δ) :
    ContDiff ℝ 2 (Driver.truncate r hd φ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro V
  by_cases hv : pivotProduct r V = 0
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have H := (pivotProduct_smooth r).continuous.tendsto V
    rw [hv] at H
    filter_upwards [H.eventually (cutoff δ hd).eventuallyEq_one] with W hw
    simp [Driver.truncate,mask,hw]
  exact (mask_smooth r hd).contDiffAt.mul (h V hv)

def Safe (r : Fin n) (U : ℝ → Ω → Frame n) (M : Mesh T) (k : ℕ) :=
  {x | ∀ N j, j ≤ M.size N → scale k ≤ ‖pivotProduct r (U (M.time N j) x)‖}

omit [IsProbabilityMeasure P] in
theorem safe_meas (p : ContinuousFrame P ℱ U) (r : Fin n) (ht : 0 ≤ T) (M : Mesh T) (k : ℕ) :
    MeasurableSet (Safe r U M k) := by
  simp only [Safe,ofPred_forall]
  refine MeasurableSet.iInter fun N => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const ?_
  exact (((pivotProduct_smooth r).continuous.comp continuous_subtypeVal).comp_stronglyMeasurable
    ((frame_observed p _ (M.nonneg ht N j)).mono (ℱ.le _))).measurable.norm

theorem safe_prob (p : ContinuousFrame P ℱ U) (h : Inside P U r) (ht : 0 ≤ T) (M : Mesh T) :
    Tendsto (fun k => P.real (Safe r U M k)ᶜ) atTop (𝓝 0) := by
  apply rare (fun k => (safe_meas p r ht M k).compl)
  filter_upwards [p.paths,h] with x hx h'
  have hc : ContinuousOn (fun s => ‖pivotProduct r (U s x)‖) (Icc 0 T) :=
    (((pivotProduct_smooth r).continuous.comp continuous_subtypeVal).comp_continuousOn
      (hx.mono Icc_subset_Ici_self)).norm
  obtain ⟨t,ht',hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht) hc
  have hs : Tendsto scale atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hz : pivotProduct r (U t x) ≠ 0 := (pivotProduct_ne r _).mpr (h' t ht'.1)
  filter_upwards [hs.eventually (gt_mem_nhds (norm_pos_iff.mpr hz))] with k hk
  exact not_not.mpr (show x ∈ Safe r U M k from fun N j hj =>
    le_trans (le_of_lt hk) (hmin (M.mem ht hj)))


theorem local_zero (p : ContinuousFrame P ℱ U) (h : Inside P U r)
    (ht : 0 ≤ T) (M : Mesh T) {Z : ℕ → ℕ → Ω → ℝ} {Y : ℕ → Ω → ℝ}
    (hz : ∀ k, TendstoInMeasure P (Z k) atTop (fun _ => 0))
    (he : ∀ k, ∀ᶠ N in atTop, ∀ x ∈ Safe r U M k, Z k N x = Y N x) :
    TendstoInMeasure P Y atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ =>
    h.trans_le measureReal_nonneg, ?_⟩
  intro η hη
  obtain ⟨k,hk⟩ := ((safe_prob p h ht M).eventually (gt_mem_nhds (half_pos hη))).exists
  have K := tendstoInMeasure_iff_measureReal_norm.mp (hz k) ε hε
  filter_upwards [he k,K.eventually (gt_mem_nhds (half_pos hη))] with N hN hn
  have H := add_lt_add hk hn
  rw [add_halves] at H
  refine lt_of_le_of_lt ((measureReal_mono ?_).trans (measureReal_union_le _ _)) H
  intro x hx
  by_cases hs : x ∈ Safe r U M k
  · right
    change ε ≤ ‖Z k N x - 0‖
    rw [hN x hs]
    exact hx
  exact Or.inl hs

omit m in
theorem ito_eq (M : Mesh T) (N : ℕ) {x : Ω} {J : Coefficients n}
    (he : ∀ i j l, l < M.size N → K i j (U (M.time N l) x) = J i j (U (M.time N l) x)) :
    itoSum K U B M N x = itoSum J U B M N x := by
  unfold itoSum ito
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l hl => ?_
  rw [he i j l (Finset.mem_range.mp hl)]

end FlagAreas.Driver
