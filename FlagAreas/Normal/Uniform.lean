module

public import FlagAreas.Normal.Right
public import FlagAreas.Simplex.Reference

/-! The pivot weights of a volume-distributed flag are uniform on the simplex. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

open Dirichlet Surface

def pivot (r : Fin n) (W : FullFlag n) : Coord n := W.weights r

theorem pivot_cont (r : Fin n) : Continuous (pivot r) := continuous_pi fun i => weight_cont r i

theorem rotate_right (V : Frame n) :
    (sigma n).map (fun x => rotated x V) = (sigma n).map squared := by
  have H := Surface.invariant (rightIso V)
  change (sigma n).map (squared ∘ Surface.act (rightIso V)) = _
  rw [← Measure.map_map squared_cont.measurable H.measurable,H.map_eq]

theorem rotate_left (x : Sphere n) (r : Fin n) :
    (haar n).map (rotated x) = (volume n).map (pivot r) := by
  obtain ⟨U,h⟩ := rotated_flag x r
  have he : rotated x = (pivot r ∘ flag) ∘ (U * ·) := funext h
  rw [he,← Measure.map_map ((pivot_cont r).measurable.comp (flag_measurable n))
    (measurable_const_mul _),Measure.IsMulLeftInvariant.map_mul_left_eq_self,volume,
    Measure.map_map (pivot_cont r).measurable (flag_measurable n)]

theorem pivot_law (r : Fin n) : (volume n).map (pivot r) = (sigma n).map squared := by
  have := Surface.probability (show 0 < n from r.pos)
  have hc := rotated_cont n
  ext E he
  have K := (Measure.prod_apply (μ := sigma n) (ν := haar n) (hc.measurable he)).symm.trans
    (Measure.prod_apply_symm (hc.measurable he))
  have L (x : Sphere n) : haar n (rotated x ⁻¹' E) = (volume n).map (pivot r) E := by
    have H := hc.comp ((continuous_const (y := x)).prodMk continuous_id)
    rw [← Measure.map_apply (show Measurable (rotated x) from H.measurable) he,rotate_left x r]
  have R (V : Frame n) : sigma n ((fun x => rotated x V) ⁻¹' E) = (sigma n).map squared E := by
    have H := hc.comp (continuous_id.prodMk (continuous_const (y := V)))
    rw [← Measure.map_apply (show Measurable (fun x => rotated x V) from H.measurable) he,rotate_right]
  change (∫⁻ x, haar n (rotated x ⁻¹' E) ∂sigma n) =
    ∫⁻ V, sigma n ((fun x => rotated x V) ⁻¹' E) ∂haar n at K
  simpa only [L,R,lintegral_const,measure_univ,mul_one] using K

theorem pivot_uniform (r : Fin n) {μ : Measure (Coord n)} [IsFiniteMeasure μ]
    (h : Reference μ) : (volume n).map (pivot r) = Dirichlet.law 0 μ :=
  (pivot_law r).trans (Surface.uniform r.pos h)

theorem volume_inside (r : Fin n) : ∀ᵐ W ∂volume n, W ∈ interior r := by
  obtain ⟨μ,hμ,h⟩ := reference_exists r.pos
  have H := h.law_inside 0
  rw [← pivot_uniform r h] at H
  exact (ae_of_ae_map (pivot_cont r).measurable.aemeasurable H).mono fun _ hx => hx.1

end FlagAreas.Normal
