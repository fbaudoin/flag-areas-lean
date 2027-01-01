module

public import FlagAreas.Doob.Half

/-! A density for the midpoint restricted to an arbitrary first-half event. -/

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

def part (b t : ℝ) (z : Row n) (R : Measure (Pinned.Path n)) [IsProbabilityMeasure R]
    (A : Set (Pinned.Path n)) (w : Row n) : ℝ≥0∞ :=
  density b t z w * half R (endpoint t) (polar z w) A

theorem part_meas (hn : 0 < n) (b t : ℝ) (z : Row n) (R : Measure (Pinned.Path n))
    [IsProbabilityMeasure R] (hA : MeasurableSet A) : Measurable (part b t z R A) :=
  (left_meas hn b t z).mul ((Kernel.measurable_coe _ hA).comp (Surface.polar_meas z))

omit [IsProbabilityMeasure R] in
theorem polar_endpoint (hz : z ∈ regularSphere n) (p : Source b z R) (t : ℝ) :
    ∀ᵐ γ ∂R, polar z (position t γ) = project (endpoint t γ) := by
  filter_upwards [p.good,regular_ae p t] with γ hg hw
  rw [Surface.position_eq (nonzero hz) t hg,Surface.polar_vector (nonzero hz) (project (endpoint t γ)) hw]

theorem restricted (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hz : z ∈ regularSphere n) (p : Source b z R) (hA : MeasurableSet A)
    {f : Row n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ γ in A, f (position t γ) ∂R) =
      ∫⁻ w, part b t z R A w * f w ∂normalized n := by
  have hn' : 0 < n := by omega
  obtain ⟨μ,hμ,ref⟩ := reference_exists hn'
  have hv := (Surface.vector_cont z).measurable
  have hk := Kernel.measurable_coe (half R (endpoint t)) hA
  have H := disintegrate (R := R) (t := t) hA (hf.comp hv)
  erw [project_law ref hn hb ht hz (endpoint_meas t) (p.lifted ref t ht),
    lintegral_withDensity_eq_lintegral_mul _ (heat_meas hn' b t _) ((hf.comp hv).mul hk),
    ← Surface.normalized_polar hn' ref (nonzero hz),
    lintegral_map ((heat_meas hn' b t _).mul ((hf.comp hv).mul hk)) (Surface.polar_meas z)] at H
  refine Eq.trans ?_ (H.symm.trans ?_)
  · exact lintegral_congr_ae (ae_restrict_of_ae
      (p.good.mono fun _ hg => congrArg f (Surface.position_eq (nonzero hz) t hg)))
  apply lintegral_congr
  intro w
  simp only [Pi.mul_apply,Function.comp_apply,Surface.vector_polar (nonzero hz)]
  rw [part,mul_assoc,mul_comm (f w)]
  rfl


theorem pair_events [IsFiniteMeasure μ] (ref : Reference μ) (hn : 2 ≤ n) (hb : b ≠ 0)
    (ht : 0 < t) (hz : z ∈ regularSphere n) (p : Source b z R)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Pinned.join μ b t (masses z) R (endpoint t) (univ ×ˢ (A ×ˢ B)) =
      (Pinned.mass b t (masses z))⁻¹ * ∫⁻ γ in B, part b t z R A (position t γ) ∂R := by
  have hn' : 0 < n := by omega
  have := midpoint_prob ref hn hb ht hz (μ := μ)
  have hm := heat_meas hn' b t (masses z)
  have ha := Kernel.measurable_coe (half R (endpoint t)) hA
  have hc := Kernel.measurable_coe (half R (endpoint t)) hB
  rw [Pinned.join,Measure.compProd_apply_prod MeasurableSet.univ (hA.prod hB),
    Measure.restrict_univ,Pinned.midpoint,lintegral_smul_measure,mid]
  simp only [Kernel.prod_apply,Measure.prod_prod,smul_eq_mul]
  congr 1
  have H := disintegrate (R := R) (t := t) hB (hm.mul ha)
  erw [project_law ref hn hb ht hz (endpoint_meas t) (p.lifted ref t ht),
    lintegral_withDensity_eq_lintegral_mul _ hm ((hm.mul ha).mul hc)] at H
  erw [lintegral_withDensity_eq_lintegral_mul _ (hm.pow_const 2) (ha.mul hc)]
  simp only [Pi.mul_apply,sq,mul_assoc] at H ⊢
  refine H.trans ?_
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (polar_endpoint hz p t)] with γ h
  rw [← h]
  rfl

theorem regular_volume (hn : 0 < n) :
    ∀ᵐ w ∂normalized n, w ∈ regularSphere n := by
  obtain ⟨μ,_,ref⟩ := reference_exists hn
  exact (ae_map_iff Surface.row_meas.aemeasurable regular_meas).mpr (Surface.inside_ae hn ref)

end FlagAreas.Doob
