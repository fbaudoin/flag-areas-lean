module

public import FlagAreas.Variation.Motion
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Equivalence to Lebesgue measure for nonsingular Gaussian blocks. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry ProbabilityTheory
open scoped NNReal Matrix.Norms.Operator MatrixOrder

@[expose] public noncomputable section

namespace FlagAreas.Variation

variable {n d : ℕ}

open Gaussian

theorem pi_ac {E : Type*} [MeasurableSpace E] {μ ν : Fin d → Measure E}
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] (h : ∀ i, μ i ≪ ν i) :
    Measure.pi μ ≪ Measure.pi ν := by
  induction d with
  | zero =>
    rw [Measure.pi_of_empty μ,Measure.pi_of_empty ν]
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => E) 0
    have H := (h 0).prod (ih (μ := fun j => μ ((0 : Fin (d+1)).succAbove j))
      (ν := fun j => ν ((0 : Fin (d+1)).succAbove j)) (fun _ => h _))
    rw [← ((measurePreserving_piFinSuccAbove μ 0).symm e).map_eq,
      ← ((measurePreserving_piFinSuccAbove ν 0).symm e).map_eq]
    exact H.map e.symm.measurable

def Equivalent {E : Type*} [MeasurableSpace E] (μ ν : Measure E) := μ ≪ ν ∧ ν ≪ μ

theorem standard_equiv :
    Equivalent (stdGaussian (State n)) volume := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  have : (volume.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have ha := Measure.absolutelyContinuous_isAddHaarMeasure (volume.map e) volume
  have hb := Measure.absolutelyContinuous_isAddHaarMeasure volume (volume.map e)
  rw [← map_pi_eq_stdGaussian]
  exact ⟨((pi_ac (ν := fun _ => volume) (fun _ => gaussianReal_absolutelyContinuous 0
    (one_ne_zero : (1 : ℝ≥0) ≠ 0))).map e.continuous.measurable).trans ha,
    hb.trans ((pi_ac (μ := fun _ => volume) (fun _ => gaussianReal_absolutelyContinuous' 0
      (one_ne_zero : (1 : ℝ≥0) ≠ 0))).map e.continuous.measurable)⟩

theorem multi_equiv {S : Matrix (Fin n) (Fin n) ℝ} (h : S.PosDef) :
    Equivalent (multivariateGaussian 0 S) volume := by
  have hs : IsUnit (CFC.sqrt S) := by
    apply isUnit_of_mul_isUnit_left (y := CFC.sqrt S)
    rw [CFC.sqrt_mul_sqrt_self S h.posSemidef.nonneg]
    exact h.isUnit
  have hc : IsUnit (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) := hs.map _
  let e := ContinuousLinearEquiv.ofUnit hc.unit
  have : (volume.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have ha := Measure.absolutelyContinuous_isAddHaarMeasure (volume.map e) volume
  have hb := Measure.absolutelyContinuous_isAddHaarMeasure volume (volume.map e)
  simp only [multivariateGaussian,zero_add]
  exact ⟨(standard_equiv.1.map e.continuous.measurable).trans ha,
    hb.trans (standard_equiv.2.map e.continuous.measurable)⟩


theorem centered_equiv {μ : Measure (State n)} {B : Cov n}
    (h : Gaussian.Centered μ B) (hs : ∀ i j, B i j = B j i) (hp : Definite B) :
    Equivalent μ volume := by
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of B
  have E (u v : Coord n) : u ⬝ᵥ S *ᵥ v = ∑ i, ∑ j, B i j * (u i * v j) := by
    simp only [dotProduct,mulVec,S,of_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have H : S.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j
      simp [S,hs j i]
    intro u hu
    rw [star_trivial,E]
    exact hp u hu
  have : IsGaussian μ := h.1
  have e : μ = multivariateGaussian 0 S := by
    apply IsGaussian.ext
    · simpa only [id_eq,integral_id_multivariateGaussian] using h.2.1
    rw [h.2.2]
    ext x y
    rw [form_apply,covarianceBilin_multivariateGaussian H.posSemidef,E]
  rw [e]
  exact multi_equiv H

theorem blocks_equiv {μ : Measure (Blocks n d)} {C : Fin d → Cov n}
    (h : Gaussian.Independent μ C) (hs : ∀ k i j, C k i j = C k j i)
    (hp : ∀ k, Definite (C k)) : Equivalent μ volume := by
  let ν (i : Fin d) := μ.map (fun z => z i)
  have hg (i : Fin d) : IsGaussian (ν i) := (h.2 i).1
  have he (i : Fin d) : Equivalent (ν i) volume := centered_equiv (h.2 i) (hs i) (hp i)
  rw [h.1]
  exact ⟨pi_ac (ν := fun _ => volume) (fun i => (he i).1),
    pi_ac (μ := fun _ => volume) (fun i => (he i).2)⟩

end FlagAreas.Variation
