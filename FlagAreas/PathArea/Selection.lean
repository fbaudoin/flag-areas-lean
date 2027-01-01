module

public import FlagAreas.PathArea.Functional

/-! Choose the subsequences once under a reference law, at the countably many
times needed to read the continuous version. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open FlagAreas.Construction FlagAreas.Construction.Dyadic FlagAreas.Symmetry
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.PathArea

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n}
    {r : Fin n} {T : ℝ}

variable {A : ℝ → Ω → State n}

theorem select (h : IsArea P r (flagCoordinates (projection U) r) A)
    (hc : ∀ᵐ x ∂P, ContinuousOn (fun t => A t x) (Ici 0)) :
    ∃ a : Selection n, ∀ᵐ x ∂P,
      Regular (fun t => raw a r t (flagPath U x)) ∧
        ∀ t, 0 ≤ t → area a r t (flagPath U x) = A t x := by
  have H (t : ℝ) (j : Fin n) : ∃ f : ℕ → ℕ, 0 ≤ t →
      ∀ᵐ x ∂P, Tendsto (fun k => chartSum r j (coord r) t (f k) (flagPath U x))
        atTop (𝓝 (A t x j)) := by
    by_cases ht : 0 ≤ t
    · obtain ⟨f,_,hf⟩ := (h t ht j).exists_seq_tendsto_ae
      refine ⟨f,fun _ => ?_⟩
      simp only [chartSum,endpointSum,sum_flag U r j ht]
      exact hf
    · exact ⟨id,fun he => (ht he).elim⟩
  choose a ha using H
  refine ⟨a,?_⟩
  have he (k i : ℕ) :
      ∀ᵐ x ∂P, raw a r (point k i) (flagPath U x) = A (point k i) x := by
    have ht : 0 ≤ point k i := by unfold point; positivity
    filter_upwards [ae_all_iff.mpr (fun j => ha _ j ht)] with x hx
    ext j
    exact (hx j).limUnder_eq
  filter_upwards [hc, ae_all_iff.mpr (fun k => ae_all_iff.mpr (he k))] with x hx hy
  refine ⟨regular_of_continuous hx hy, fun t ht => ?_⟩
  rw [area,max_eq_left ht]
  exact version_eq hx hy ht

theorem regular_meas (a : Selection n) (r : Fin n) :
    MeasurableSet {w | Regular (fun t => raw a r t w)} :=
  measurable_regular (X := raw a r) (fun u _ => raw_meas a r u)

theorem area_continuous (a : Selection n) (r : Fin n) {w : Paths n}
    (h : Regular (fun t => raw a r t w)) :
    Continuous (fun t => area a r t w) :=
  h.continuous.comp_continuous (continuous_id.max continuous_const) (fun _ => le_max_right _ _)

end FlagAreas.PathArea
