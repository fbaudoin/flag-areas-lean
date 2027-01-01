module

public import FlagAreas.Doob.Cylinder

/-! The pinned loop is a Doob bridge on every strictly shorter time interval. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Doob

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}

variable [IsProbabilityMeasure R] {A B : Set (Pinned.Path n)}

open Uniqueness (slice slice_pi generate)

variable {S : Finset ℝ≥0} {F : ℝ≥0 → Set (ℝ≥0 → Row n)}

def weighted (b t s : ℝ) (z : Row n) (R : Measure (Pinned.Path n)) :=
  (density b t z z)⁻¹ • R.withDensity (fun γ => density b (t-s) (position s γ) z)

omit [IsProbabilityMeasure R] in
theorem weighted_apply {E : Set (ℝ≥0 → Row n)} (hE : MeasurableSet E) :
    (weighted b t s z R).map (history s) E =
      (density b t z z)⁻¹ * ∫⁻ γ in history s ⁻¹' E, density b (t-s) (position s γ) z ∂R := by
  rw [Measure.map_apply (history_meas s) hE,weighted,smul_apply,
    smul_eq_mul,withDensity_apply _ (history_meas s hE)]

/-- Up to every time strictly before the return, the joined path has the
ordinary path law weighted by the ratio of remaining to total heat density. -/
theorem bridge_law [IsFiniteMeasure μ] (ref : Reference μ)
    (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (hs : 0 ≤ s) (hst : s < t) :
    (bridge μ b t z R).map (observed (t/2) s) =
      (weighted b t s z R).map (history s) := by
  have ht := hs.trans_lt hst
  have hm := observed_meas (n := n) (t/2) s
  have := (p.loop_law ref hn hb hz.2 (nonzero hz) ht).probability
  by_cases h : s ≤ t/2
  · ext E hE
    rw [Measure.map_apply hm hE,weighted_apply hE]
    exact early ref hn hb ht hz p hs h hE
  have H (S : Finset ℝ≥0) (F : ℝ≥0 → Set (ℝ≥0 → Row n))
      (hf : ∀ i ∈ S, F i ∈ slice (Row n) i) :
      (bridge μ b t z R).map (observed (t/2) s) (⋂ i ∈ S, F i) =
        (weighted b t s z R).map (history s) (⋂ i ∈ S, F i) := by
    have hE : MeasurableSet (⋂ i ∈ S, F i) := by
      refine MeasurableSet.biInter S.countable_toSet fun i hi => ?_
      obtain ⟨G,hG,eG⟩ := hf i hi
      rw [← eG]
      exact measurable_pi_apply _ hG
    rw [Measure.map_apply hm hE,weighted_apply hE]
    exact late_cylinder ref hn hb p hz ht (lt_of_not_ge h) hst hf
  refine ext_of_generate_finite _ (generate (Row n))
    (isPiSystem_piiUnionInter _ (slice_pi (Row n)) _) ?_ ?_
  · rintro _ ⟨S,_,F,hf,rfl⟩
    exact H S F hf
  simpa using H ∅ (fun _ => univ) (by simp)

theorem history_formula [IsFiniteMeasure μ] (ref : Reference μ)
    (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (hs : 0 ≤ s) (hst : s < t)
    {E : Set (ℝ≥0 → Row n)} (hE : MeasurableSet E) :
    bridge μ b t z R (observed (t/2) s ⁻¹' E) =
      (density b t z z)⁻¹ * ∫⁻ γ in history s ⁻¹' E, density b (t-s) (position s γ) z ∂R := by
  rw [← Measure.map_apply (observed_meas (t/2) s) hE,bridge_law ref hn hb p hz hs hst,
    weighted_apply hE]


/-- Existence of a pinned Berger loop with both the bridge history laws
and the exact winding probabilities. -/
theorem sphere (hn : 2 ≤ n) (hb : b ≠ 0) (hz : OnSphere z)
    (hne : ∀ i, z i ≠ 0) :
    ∃ R : ProbabilityMeasure (Pinned.Path n), Source b z R ∧
      ∀ T : ℝ, 0 < T → ∃ Q : ProbabilityMeasure (SamplePair n),
        LoopLaw Q b T z ∧ ∀ s : ℝ, 0 ≤ s → s < T →
          (Q : Measure _).map (observed (T/2) s) =
            (weighted b T s z R).map (history s) := by
  obtain ⟨Q,hQ⟩ := source_exists hn hb hz hne
  obtain ⟨μ,_,ref⟩ := reference_exists (show 0 < n by omega)
  refine ⟨Q,hQ,fun T hT => ?_⟩
  have H := hQ.loop_law ref hn hb hz hne hT
  exact ⟨⟨_,H.probability⟩,H,fun _ hs hst => bridge_law ref hn hb hQ
    ⟨fun i => pow_pos (norm_pos_iff.mpr (hne i)) _,hz⟩ hs hst⟩

end FlagAreas.Doob
