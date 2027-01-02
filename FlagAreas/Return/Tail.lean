module

public import FlagAreas.Return.Forward

/-! A uniform modulus estimate at the terminal endpoint, valid under return conditioning. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Return

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge Spectral
open scoped FlagAreas.Normal
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}


variable {A : Set (Pinned.Path n)} {E : Set (ℝ≥0 → Row n)} {D : Set (Row n)}
    [IsProbabilityMeasure R]
open Doob (Past history observed)


theorem tail (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) {a : ℝ≥0} (ha : 0 < a) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      ∀ D : Set (Row n), MeasurableSet D →
        R.real (position (a+a : ℝ) ⁻¹' D ∩ backward a ⁻¹' fast (shortTime k) ε) ≤
          c k * R.real (position (a+a : ℝ) ⁻¹' D) := by
  let r : Fin n := ⟨0,by omega⟩
  obtain ⟨Q,U,q⟩ := Spherical.driver r b
  obtain ⟨W,hw,h1,H⟩ := quick_bound p q r a he
  obtain ⟨K,hK,G⟩ := compare hn hb p hz (show 0 < (a : ℝ) from ha)
  refine ⟨fun k => K*K*(Q : Measure _).real (jump U (shortTime k) W),?_,?_⟩
  · simpa only [mul_zero] using (small_jump q hw h1).const_mul (K*K)
  filter_upwards [short_limit.eventually (gt_mem_nhds ha)] with k hk D hD
  have H' := H (shortTime k) hk.le D hD
  have L' := G {x | x a ∈ D} (measurable_pi_apply _ hD)
  have J := G ({x | x 0 ∈ D} ∩ fast (shortTime k) ε)
    ((measurable_pi_apply (0:ℝ≥0) hD).inter (fast_meas _ _))
  have ea : backward (n := n) a ⁻¹' {x | x a ∈ D} = position a ⁻¹' D := by
    ext γ
    simp [backward,offset]
  have eb : forward (n := n) a ⁻¹' {x | x a ∈ D} = position (a+a : ℝ) ⁻¹' D := by
    ext γ
    simp [forward,offset]
  have ec : backward (n := n) a ⁻¹' {x | x 0 ∈ D} = position (a+a : ℝ) ⁻¹' D := by
    ext γ
    simp [backward,offset]
  rw [ea,eb] at L'
  rw [preimage_inter,ec] at J
  rw [map_measureReal_apply_of_aemeasurable (Doob.pos_meas a).aemeasurable hD] at H'
  refine J.trans ((mul_le_mul_of_nonneg_left H' hK.le).trans ?_)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right L' measureReal_nonneg) hK.le).trans_eq ?_
  ring

end FlagAreas.Return
