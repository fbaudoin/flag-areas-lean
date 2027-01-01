module

public import FlagAreas.Area.Vertical
public import FlagAreas.Area.Slutsky

/-! The area limit for the full unitary process, by comparison with the
windings. The vertical error divided by time vanishes in probability. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Area

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}

theorem entries (p : ContinuousFrame P ℱ U) (t : ℝ) (i j : Fin n) :
    Measurable fun ω => U t ω i j := by
  rcases lt_or_ge t 0 with ht | ht
  · exact p.negative t ht i j
  · exact (p.entry ⟨t, ht⟩ i j).mono (ℱ.le _) le_rfl

theorem affine_entries (p : ContinuousFrame P ℱ U) (r : Fin n) (t : ℝ) (i j : Fin n) :
    Measurable fun ω => affine U r t ω i j :=
  (entries p t i j).div (entries p t r j)

theorem IsArea.measurable (p : ContinuousFrame P ℱ U) {A : ℝ → Ω → State n}
    (h : IsArea P r (affine U r) A) {t : ℝ} (ht : 0 ≤ t) : AEMeasurable (A t) P := by
  have H (j : Fin n) : AEMeasurable (fun ω => A t ω j) P :=
    (h t ht j).aemeasurable (fun N =>
      (partitionSum_measurable 0 r j (affine_entries p r) (Mesh.uniform t) N).aemeasurable)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp_aemeasurable
    (AEMeasurable.of_eval H)

theorem tail_limit [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Y A : Ω → ℝ}
    {t ε η : ℝ} (ht : 0 < t) (hε : 0 < ε) (hη : 0 < η)
    (h : TendstoInMeasure P X atTop A)
    (h' : ∀ᶠ N in atTop, P.real {ω | ε/2 ≤ ‖t⁻¹ * X N ω - t⁻¹ * Y ω‖} < η/2) :
    P.real {ω | ε ≤ ‖t⁻¹ * A ω - t⁻¹ * Y ω‖} < η := by
  have H := tendstoInMeasure_iff_measureReal_norm.mp h (t * (ε/2)) (by positivity)
  obtain ⟨N,hN,hN'⟩ := (h'.and (H.eventually (gt_mem_nhds (half_pos hη)))).exists
  apply lt_of_le_of_lt _ (show _ < η from (add_lt_add hN hN').trans_eq (add_halves η))
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  by_cases hx : ε/2 ≤ ‖t⁻¹ * X N ω - t⁻¹ * Y ω‖
  · exact Or.inl hx
  right
  change t * (ε/2) ≤ ‖X N ω - A ω‖
  rw [← le_inv_mul_iff₀ ht, ← Real.norm_of_nonneg (inv_nonneg.mpr ht.le), ← norm_mul,
    mul_sub, norm_sub_rev]
  have H' := norm_sub_le_norm_sub_add_norm_sub (t⁻¹ * A ω) (t⁻¹ * X N ω) (t⁻¹ * Y ω)
  change ε ≤ ‖t⁻¹ * A ω - t⁻¹ * Y ω‖ at hω
  linarith

theorem unitary_small [IsProbabilityMeasure P] (hn : 2 ≤ n) (hv : InChart V r)
    (p : ContinuousFrame P ℱ U) (init : ∀ᵐ ω ∂P, U 0 ω = V)
    (problem : MatrixProblem direction P ℱ U) {A : ℝ → Ω → State n}
    (area : IsArea P r (affine U r) A) (j : Fin n) :
    TendstoInMeasure P (fun t ω => t⁻¹ * A t ω j - t⁻¹ * wind (rowPath U r) t ω j)
      atTop (fun _ => 0) := by
  have H := problem.nonexit (fun X => unitary_data X r) hn hv p.paths init
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  simp only [sub_zero]
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ =>
    h.trans_le measureReal_nonneg, ?_⟩
  intro η hη
  have L : Tendsto (fun t : ℝ => 2 / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hd : 0 < η/2/3 * (min (ε/2) 1)^2 := by positivity
  filter_upwards [L.eventually (gt_mem_nhds hd), eventually_gt_atTop 0] with t hl ht
  refine tail_limit ht hε hη (area t ht.le j) ?_
  let M := Mesh.uniform t
  let Z (k N : ℕ) (ω : Ω) :=
    t⁻¹ * meshSum (view (error 0 r j (scale k) (scale_pos k))) U M N ω
  refine tail_of_agree (Z := Z) ?_ (half_pos hη) ?_ ?_
  · intro k N
    have hw := wind_measurable (Z := rowPath U r) t (fun s _ i => entries p s r i)
    have hw' := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable.comp hw
    exact measurableSet_eq_fun
      (measurable_const.mul (meshSum_measurable p M ht.le
        (error_smooth 0 r j (scale_pos k)).continuous N))
      ((measurable_const.mul hw').sub (measurable_const.mul
        (partitionSum_measurable 0 r j (affine_entries p r) M N)))
  · intro k
    refine error_tail p problem 0 t⁻¹ r j (scale_pos k) M ht.le (half_pos hε) ?_
    rwa [show 2*t⁻¹^2*t = 2/t by field_simp]
  · filter_upwards [p.paths,H] with ω hp hω
    filter_upwards [mesh_agree 0 r j ω M ht.le hp hω] with k hk
    filter_upwards [hk] with N hN
    unfold Z
    rw [hN, mul_sub]
    rfl

theorem unitary_flag_area_limit (hn : 2 ≤ n) (hv : InChart V r)
    (P : ProbabilityMeasure Ω) (p : ContinuousFrame P ℱ U)
    (init : ∀ᵐ ω ∂(P : Measure Ω), U 0 ω = V) (problem : MatrixProblem direction P ℱ U)
    {A : ℝ → Ω → State n}
    (area : IsArea P r (flagCoordinates (fun t ω => flag (U t ω)) r) A) :
    Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  rw [flagCoordinates_eq] at area
  refine transfer_limit P ?_ ?_ (unitary_matrix_limit hn hv P p init problem) ?_
  · intro t
    exact (wind_measurable (Z := rowPath U r) t (fun s _ i => entries p s r i)).const_smul t⁻¹
  · intro t ht
    exact (area.measurable p ht).const_smul t⁻¹
  · exact unitary_small hn hv p init problem area

end FlagAreas.Area
