module

public import FlagAreas.Symmetry.Haar
public import FlagAreas.Affine.Local
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The normalized bi-invariant volume of the unitary group. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

open TopologicalSpace

scoped instance frameMeasurable (n : ℕ) : MeasurableSpace (Frame n) := borel _
scoped instance frameBorel (n : ℕ) : BorelSpace (Frame n) := ⟨rfl⟩

scoped instance frameGroup (n : ℕ) : IsTopologicalGroup (Frame n) where
  continuous_mul := Continuous.subtype_mk ((continuous_subtypeVal.comp continuous_fst).mul
    (continuous_subtypeVal.comp continuous_snd)) _
  continuous_inv := Continuous.subtype_mk (continuous_subtypeVal.star) _

def entire (n : ℕ) : PositiveCompacts (Frame n) := ⟨⟨univ,isCompact_univ⟩,by simp⟩

def haar (n : ℕ) : Measure (Frame n) := Measure.haarMeasure (entire n)

instance : IsProbabilityMeasure (haar n) :=
  ⟨Measure.haarMeasure_self (K₀ := entire n)⟩

instance : (haar n).IsHaarMeasure := by unfold haar; infer_instance

instance : (haar n).IsMulRightInvariant := by
  constructor
  intro g
  have : IsProbabilityMeasure ((haar n).map (· * g)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem integral_flow (hh : Skew H) (t : ℝ) :
    (∫ U : Frame n, F (flow U H t) ∂haar n) = ∫ U : Frame n, F U ∂haar n := by
  let W : Frame n := ⟨flow 1 H t,flow_unitary _ hh _⟩
  have E (U : Frame n) : flow U H t = ((U * W : Frame n) : Mat n) := by
    change (U:Mat n) * _ = (U:Mat n) * ((1:Mat n) * _)
    rw [one_mul]
  simp_rw [E]
  exact integral_mul_right_eq_self (fun U : Frame n => F U) W

end FlagAreas.Normal
