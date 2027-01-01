module

public import FlagAreas.Rotate.Pair

/-! Composition with another locally smooth coefficient along the same path. -/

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


variable {X Y : ℝ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem coincide {k : ℕ} (h : Integral P ℱ U f X) (h' : Integral P ℱ U (trim r f k) Y)
    (ht : 0 ≤ t) :
    ∀ᵐ x ∂P, (∀ s ∈ Icc 0 t, scale k ≤ ‖pivotProduct r (U s x)‖) → Y t x = X t x := by
  let M := Mesh.uniform t
  obtain ⟨i,hi,H⟩ := (h.2 t ht M).exists_seq_tendsto_ae
  obtain ⟨j,hj,H'⟩ := ((h'.2 t ht M).comp hi.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [H,H'] with x hx hx' he
  have hs : x ∈ Safe r U M k := fun N l hl => he _ (M.mem ht hl)
  exact tendsto_nhds_unique hx' ((hx.comp hj.tendsto_atTop).congr'
    (.of_forall fun l => (trim_sum M (i (j l)) hs).symm))

def same (r : Fin n) (U : ℝ → Ω → Frame n) (X : ℝ → Ω → ℝ)
    (Y : ℕ → ℝ → Ω → ℝ) (M : Mesh T) (k : ℕ) :=
  Safe r U M k ∩ {x | ∀ N j, j ≤ M.size N → Y k (M.time N j) x = X (M.time N j) x}

variable {Z : ℕ → ℝ → Ω → ℝ}

theorem same_prob (p : ContinuousFrame P ℱ U) (hi : Inside P U r)
    (h : Integral P ℱ U f X) (hz : ∀ k, Integral P ℱ U (trim r f k) (Z k))
    (ht : 0 ≤ T) (M : Mesh T) :
    Tendsto (fun k => P.real (same r U X Z M k)ᶜ) atTop (𝓝 0) := by
  apply rare
  · intro k
    apply MeasurableSet.compl
    apply (safe_meas p r ht M k).inter
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun N => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => ?_
    have hj := M.nonneg ht N j
    exact measurableSet_eq_fun (((hz k).1 _ hj).mono (ℱ.le _) le_rfl)
      ((h.1 _ hj).mono (ℱ.le _) le_rfl)
  have he := ae_all_iff.mpr fun k => ae_all_iff.mpr fun N => ae_all_iff.mpr fun j =>
    coincide h (hz k) (M.nonneg ht N j)
  filter_upwards [he,path_safe p hi ht] with x hx h'
  filter_upwards [h'] with k hk
  apply not_not.mpr
  refine ⟨fun N j hj => hk _ (M.mem ht hj),fun N j hj => hx k N j ?_⟩
  exact fun s hs => hk s ⟨hs.1,hs.2.trans (M.mem ht hj).2⟩

theorem composition (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hi : Inside P U r) (h : Integral P ℱ U f X)
    (hf : LocalPair r f) (hφ : Smooth r φ) (ht : 0 ≤ T) (M : Mesh T) :
    Close P (ito φ U X M) (meshSum (view (Driver.weighted φ f)) U M) := by
  choose Z hz using fun k => integral_exists p hp (hf.trim_smooth k)
    (fun V => by simp [trim,Driver.weighted,hf.diag])
  intro ε hε
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ =>
    h.trans_le measureReal_nonneg, ?_⟩
  intro η hη
  obtain ⟨k,hk⟩ := ((same_prob p hi h hz ht M).eventually (gt_mem_nhds (half_pos hη))).exists
  have K := (hz k).ito_close (hφ.truncate (scale_pos k)) (hf.trim_smooth k)
    (fun V => by simp [trim,Driver.weighted,hf.diag]) p hp ht M ε hε
  filter_upwards [K.eventually (gt_mem_nhds (half_pos hη))] with N hn
  have H := add_lt_add hk hn
  rw [add_halves] at H
  refine lt_of_le_of_lt ((measureReal_mono ?_).trans (measureReal_union_le _ _)) H
  intro x hx
  by_cases hs : x ∈ same r U X Z M k
  · right
    have e : ito (truncate r (scale_pos k) φ) U (Z k) M N x = ito φ U X M N x := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      simp [truncate,mask_one (scale_pos k) (hs.1 N j hj'.le),hs.2 N j hj'.le,hs.2 N _ hj']
    have E : meshSum (view (Driver.weighted (truncate r (scale_pos k) φ) (trim r f k))) U M N x =
        meshSum (view (Driver.weighted φ f)) U M N x := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [increments,view,Driver.weighted,trim,truncate,
        mask_one (scale_pos k) (hs.1 N j (Finset.mem_range.mp hj).le)]
    simp only [mem_ofPred_eq,e,E]
    exact hx
  exact Or.inl hs

end FlagAreas.Rotate
