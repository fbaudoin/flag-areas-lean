module

public import FlagAreas.Mixture.Limit

/-! Horizontal area partition limits for random initial frames. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Mixture

open FlagAreas.Normal FlagAreas.Construction FlagAreas.SkewProduct

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable {μ : Measure (Frame n)} {D : Directions n}

open Area PathArea Symmetry

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure P] in
theorem wind_meas (p : ContinuousFrame P ℱ U) (r : Fin n) (t : ℝ) :
    Measurable (wind (rowPath U r) t) := by
  apply wind_measurable
  intro s hs j
  exact (p.entry ⟨s,hs.1⟩ r j).mono (ℱ.le _) le_rfl

omit [IsProbabilityMeasure P] in
theorem chart_meas (p : ContinuousFrame P ℱ U) (r : Fin n) (t : ℝ) (i j : Fin n) :
    Measurable (fun x => flagCoordinates (projection U) r t x i j) := by
  apply (PathArea.chart_meas r i j).comp
  apply (flag_measurable n).comp
  rcases le_or_gt 0 t with ht|ht
  · exact Normal.observed p ht
  exact (entry_embedding n).measurable_comp_iff.mp
    (Measurable.of_eval fun i => Measurable.of_eval fun j => p.negative t ht i j)

theorem horizontal_sums (hn : 2 ≤ n) (hv : ∀ᵐ V ∂μ, InChart V r)
    (p : ContinuousFrame P ℱ U) (h0 : ∀ᵐ x ∂P, U 0 x = 1)
    (hp : MatrixProblem horizontalDir P ℱ U) :
    AllSums (μ.prod P) r (flagCoordinates (projection (motion U)) r)
      (wind (rowPath (motion U) r)) := by
  intro T ht M a j
  have q := motion_cont μ p
  apply in_measure (fun k => partitionSum_measurable a r j (chart_meas q r) M k)
    ((PiLp.continuous_apply 2 _ j).measurable.comp (wind_meas q r T))
  filter_upwards [hv] with V hV
  have hi : ∀ᵐ x ∂P, shifted V U 0 x = V := h0.mono fun _ hx => by simp [shifted,hx]
  exact (horizontal_partition_limit hn hV P.toProbabilityMeasure (shifted_cont V p)
    hi (shifted_problem V hp)).1 T ht M a j

theorem horizontal_limit (hn : 2 ≤ n) (hv : ∀ᵐ V ∂μ, InChart V r)
    (p : ContinuousFrame P ℱ U) (h0 : ∀ᵐ x ∂P, U 0 x = 1)
    (hp : MatrixProblem horizontalDir P ℱ U) :
    Tendsto (fun t => (μ.prod P).toProbabilityMeasure.map
      (fun z => t⁻¹ • wind (rowPath (motion U) r) t z)) atTop (𝓝 (limitLaw n)) := by
  apply weak (P := μ) (Q := P) (Y := fun t z => t⁻¹ • wind (rowPath (motion U) r) t z)
    (fun t => (wind_meas (motion_cont μ p) r t).const_smul t⁻¹)
  filter_upwards [hv] with V hV
  have hi : ∀ᵐ x ∂P, shifted V U 0 x = V := h0.mono fun _ hx => by simp [shifted,hx]
  exact (horizontal_partition_limit hn hV P.toProbabilityMeasure (shifted_cont V p)
    hi (shifted_problem V hp)).2

theorem horizontal_reference (hn : 2 ≤ n) (hv : ∀ᵐ V ∂μ, InChart V r)
    (p : ContinuousFrame P ℱ U) (h0 : ∀ᵐ x ∂P, U 0 x = 1)
    (hp : MatrixProblem horizontalDir P ℱ U) (hc : ∀ x, ContinuousOn (fun t => U t x) (Ici 0)) :
    ∃ a : Selection n, AreaLaw ((μ.prod P).toProbabilityMeasure.map (flagPath (motion U))) r a := by
  have q := motion_cont μ p
  have d := Normal.project q (motion_problem μ p hp hc) (.inr rfl)
  have he : ∀ᵐ z ∂μ.prod P, projection (motion U) 0 z ∈ Normal.interior r := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv,
      Measure.quasiMeasurePreserving_snd.ae h0] with z hz hx
    simp only [projection,motion,hx,mul_one,Normal.interior,mem_ofPred_eq,flag_weights]
    exact weight_pos _ _ hz
  have H : ∀ᵐ z ∂μ.prod P, ∀ t, 0 ≤ t → InChart (motion U t z) r := by
    filter_upwards [d.random_nonexit he] with z hz t ht j hj
    have hs := hz t ht j
    simp [projection,flag_weights,weights,hj] at hs
  obtain ⟨a,ha,heq⟩ := realize q (horizontal_sums hn hv p h0 hp)
    ((q.lift H).paths.mono fun _ hx => hx.2)
  refine ⟨a,ha,(horizontal_limit hn hv p h0 hp).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  apply Subtype.ext
  change (μ.prod P).map _ = ((μ.prod P).map (flagPath (motion U))).map _
  rw [scale_map q]
  exact Measure.map_congr (heq.mono fun _ hx => congrArg (t⁻¹ • ·) (hx t ht).symm)

end FlagAreas.Mixture
