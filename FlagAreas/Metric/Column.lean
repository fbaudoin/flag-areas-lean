module

public import FlagAreas.Normal.Right
public import FlagAreas.Surface.Main
public import FlagAreas.Normal.Green

/-! A column of a Haar frame has normalized spherical volume. -/

open Filter Topology MeasureTheory Set Matrix Complex
open FlagAreas.Geometry hiding normalized
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Metric

open FlagAreas.Normal Berger Surface
variable {n : ℕ} {b : ℝ} {f g : Row n → ℂ}

def column (r : Fin n) (U : Frame n) : Row n := flipFrame U r

theorem column_cont (r : Fin n) : Continuous (column r) :=
  continuous_pi fun i => continuous_subtypeVal.matrix_elem i r

def action (x : Sphere n) (V : Frame n) :=
  row (Surface.act (rightIso (flipFrame V)) x).val

theorem action_cont (n : ℕ) : Continuous (Function.uncurry (action (n := n))) := by
  apply continuous_pi
  intro i
  change Continuous (fun z : Sphere n × Frame n => ∑ j, z.1.val j * z.2 i j)
  exact continuous_finsetSum _ fun j _ =>
    ((PiLp.continuous_apply 2 _ j).comp (continuous_subtypeVal.comp continuous_fst)).mul
      ((continuous_subtypeVal.comp continuous_snd).matrix_elem i j)

theorem action_law (x : Sphere n) (r : Fin n) :
    (haar n).map (action x) = (haar n).map (column r) := by
  obtain ⟨U,hU⟩ := Berger.completion r (z := row x.val) (by
    have H := mem_sphere_zero_iff_norm.mp x.property
    unfold Berger.OnSphere
    change (∑ j, ‖x.val j‖ ^ 2) = 1
    rw [← PiLp.norm_sq_eq_of_L2,H,one_pow])
  have he : action x = column r ∘ (· * flipFrame U) := by
    funext V i
    change (row x.val ᵥ* ((V : Mat n)ᵀ)) i = ((V : Mat n) * (U : Mat n)ᵀ) i r
    rw [← hU,Matrix.mul_apply,vecMul,dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he,← Measure.map_map (column_cont r).measurable (measurable_mul_const _),
    Measure.IsMulRightInvariant.map_mul_right_eq_self]

theorem column_law (r : Fin n) : (haar n).map (column r) = normalized n := by
  have := Surface.probability r.pos
  have hc := action_cont n
  ext E he
  have K := (Measure.prod_apply (μ := sigma n) (ν := haar n) (hc.measurable he)).symm.trans
    (Measure.prod_apply_symm (hc.measurable he))
  have L (x : Sphere n) : haar n (action x ⁻¹' E) = (haar n).map (column r) E := by
    have H := hc.comp ((continuous_const (y := x)).prodMk continuous_id)
    rw [← Measure.map_apply (show Measurable (action x) from H.measurable) he,action_law x r]
  have R (V : Frame n) : sigma n ((fun x => action x V) ⁻¹' E) = normalized n E := by
    have H := Surface.invariant (rightIso (flipFrame V))
    change sigma n (((fun x : Sphere n => row x.val) ∘ Surface.act (rightIso (flipFrame V))) ⁻¹' E) = _
    rw [← Measure.map_apply (row_meas.comp H.measurable) he,
      ← Measure.map_map row_meas H.measurable,H.map_eq]
    rfl
  change (∫⁻ x, haar n (action x ⁻¹' E) ∂sigma n) =
    ∫⁻ V, sigma n ((fun x => action x V) ⁻¹' E) ∂haar n at K
  simpa only [L,R,lintegral_const,measure_univ,mul_one] using K

end FlagAreas.Metric
