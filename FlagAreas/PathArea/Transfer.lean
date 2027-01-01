module

public import FlagAreas.PathArea.Selection

/-! Continuity and all partition limits depend only on the law of the flag path. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open FlagAreas.Construction FlagAreas.Construction.Dyadic FlagAreas.Symmetry
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.PathArea

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n}
    {r : Fin n} {T : ℝ}

variable [IsProbabilityMeasure P]

theorem sums_iff (a : Selection n) (r : Fin n) (p : ContinuousFrame P ℱ U) :
    AllSums (P.map (flagPath U)) r (coord r) (area a r) ↔
      AllSums P r (flagCoordinates (projection U) r)
        (fun t x => area a r t (flagPath U x)) := by
  unfold AllSums
  refine forall_congr' fun T => forall_congr' fun ht => forall_congr' fun M =>
    forall_congr' fun b => forall_congr' fun j => ?_
  rw [tendstoInMeasure_iff_measureReal_norm,tendstoInMeasure_iff_measureReal_norm]
  have hA : Measurable (fun w => area a r T w j) :=
    (PiLp.continuous_apply 2 _ j).measurable.comp (area_meas a r T)
  have he (ε : ℝ) (i : ℕ) :
      MeasurableSet {w | ε ≤ ‖partitionSum b r j (coord r) M i w - area a r T w j‖} :=
    measurableSet_le measurable_const
      ((partitionSum_measurable b r j (coord_meas r) M i).sub hA).norm
  simp only [Measure.real,Measure.map_apply (flagPath_meas p) (he _ _),preimage_ofPred_eq,
    sum_flag U r j ht]

structure Realizes (μ : Measure (Paths n)) (r : Fin n) (a : Selection n) : Prop where
  regular : ∀ᵐ w ∂μ, Regular (fun t => raw a r t w)
  sums : AllSums μ r (coord r) (area a r)

theorem realize (p : ContinuousFrame P ℱ U) {A : ℝ → Ω → State n}
    (h : AllSums P r (flagCoordinates (projection U) r) A)
    (hc : ∀ᵐ x ∂P, ContinuousOn (fun t => A t x) (Ici 0)) :
    ∃ a : Selection n, Realizes (P.map (flagPath U)) r a ∧
      ∀ᵐ x ∂P, ∀ t, 0 ≤ t → area a r t (flagPath U x) = A t x := by
  obtain ⟨a,ha⟩ := select h.left hc
  refine ⟨a,⟨?_,(sums_iff a r p).mpr ?_⟩,ha.mono fun _ hx => hx.2⟩
  · exact (ae_map_iff (flagPath_meas p).aemeasurable (regular_meas a r)).mpr
      (ha.mono fun _ hx => hx.1)
  · intro t ht M b j
    exact (h t ht M b j).congr_right (ha.mono fun x hx => by dsimp only; rw [hx.2 t ht])

theorem Realizes.read {a : Selection n} (p : ContinuousFrame P ℱ U)
    (h : Realizes (P.map (flagPath U)) r a) :
    (∀ᵐ x ∂P, Continuous (fun t => area a r t (flagPath U x))) ∧
    AllSums P r (flagCoordinates (projection U) r)
      (fun t x => area a r t (flagPath U x)) :=
  ⟨(ae_of_ae_map (flagPath_meas p).aemeasurable h.regular).mono fun _ hx =>
    area_continuous a r hx, (sums_iff a r p).mp h.sums⟩

end FlagAreas.PathArea
