module

public import FlagAreas.Normal.Descent

/-! Quotient volume and the class of twice differentiable tests on nested flags. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

theorem entry_embedding (n : ℕ) :
    MeasurableEmbedding (Symmetry.entries (n := n)) := by
  have hc : Continuous (Symmetry.entries (n := n)) :=
    continuous_pi fun i => continuous_pi fun j =>
      (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.continuous.comp continuous_subtypeVal
  have hi : Function.Injective (Symmetry.entries (n := n)) :=
    fun U V he => Matrix.UnitaryGroup.ext U V fun i j => congrFun (congrFun he i) j
  exact (hc.isClosedEmbedding hi).measurableEmbedding

theorem flag_measurable (n : ℕ) : Measurable (flag (n := n)) := by
  intro E hE
  obtain ⟨B,hB,he⟩ := Symmetry.flag_event hE
  rw [show flag ⁻¹' E = Symmetry.entries ⁻¹' B by ext x; exact (he x).symm]
  exact (entry_embedding n).measurable hB

theorem measurable {E : Type*} [MeasurableSpace E] {f : FullFlag n → E}
    (h : Measurable (fun U : Frame n => f (flag U))) : Measurable f := by
  intro B hB
  have he := entry_embedding n
  exact ⟨Symmetry.entries '' (flag ⁻¹' (f ⁻¹' B)),he.measurableSet_image' (h hB),
    he.injective.preimage_image _⟩

def volume (n : ℕ) := (haar n).map flag

instance : IsProbabilityMeasure (volume n) :=
  (Measure.isProbabilityMeasure_map_iff (flag_measurable n).aemeasurable).mpr inferInstance

theorem integral_flag {f : FullFlag n → ℂ}
    (h : Continuous (fun U : Frame n => f (flag U))) :
    (∫ W, f W ∂volume n) = ∫ U, f (flag U) ∂haar n :=
  integral_map (flag_measurable n).aemeasurable (measurable h.measurable).aestronglyMeasurable

def rep (W : FullFlag n) := (flag_surjective W).choose

@[simp] theorem flag_rep (W : FullFlag n) : flag (rep W) = W := (flag_surjective W).choose_spec

structure Smooth (f : FullFlag n → ℂ) : Prop where
  exists_extension : ∃ F : Mat n → ℂ, ContDiff ℝ 2 F ∧ ∀ U : Frame n, F U = f (flag U)

namespace Smooth

variable {f g : FullFlag n → ℂ}

def extensor (h : Smooth f) : Mat n → ℂ := h.exists_extension.choose

theorem regular (h : Smooth f) : ContDiff ℝ 2 h.extensor := h.exists_extension.choose_spec.1

theorem eval (h : Smooth f) (U : Frame n) : h.extensor U = f (flag U) :=
  h.exists_extension.choose_spec.2 U

theorem basic (h : Smooth f) : Affine.invariant h.extensor := by
  intro U V he
  rw [h.eval,h.eval,he]

theorem continuous (h : Smooth f) : Continuous (fun U : Frame n => f (flag U)) := by
  simp_rw [← h.eval]
  exact h.regular.continuous.comp continuous_subtypeVal

theorem meas (h : Smooth f) : Measurable f := measurable h.continuous.measurable

end Smooth

end FlagAreas.Normal
