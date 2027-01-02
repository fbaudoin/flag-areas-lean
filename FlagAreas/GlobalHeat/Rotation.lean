module

public import FlagAreas.Spherical.Feller
public import FlagAreas.Spherical.Support

/-! Rotating a finite collection of sphere points into the regular chart. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.GlobalHeat

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge Spectral
open scoped FlagAreas.Normal
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}


open Spherical
open FlagAreas.Normal (haar)
open Matrix
variable {r : Fin n} {V W : Frame n}

def rotate (V : Frame n) (z : Row n) := (V : Mat n) *ᵥ z

theorem rotate_cont (V : Frame n) : Continuous (rotate V) := by
  apply continuous_pi
  intro i
  change Continuous (fun z : Row n => ∑ j, V i j * z j)
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

theorem rotate_column (V W : Frame n) (r : Fin n) :
    rotate V (Metric.column r W) = Metric.column r (V*W) := rfl

theorem rotate_mul (V W : Frame n) (z : Row n) :
    rotate V (rotate W z) = rotate (V*W) z := by
  unfold rotate
  rw [mulVec_mulVec]
  rfl

@[simp] theorem rotate_one (z : Row n) : rotate 1 z = z := one_mulVec z

theorem preserves (r : Fin n) (V : Frame n) :
    (normalized n).map (rotate V) = normalized n := by
  rw [← Metric.column_law r,Measure.map_map (rotate_cont V).measurable
    (Metric.column_cont r).measurable]
  change (haar n).map (Metric.column r ∘ (V * ·)) = _
  rw [← Measure.map_map (Metric.column_cont r).measurable (measurable_const_mul _),
    Measure.IsMulLeftInvariant.map_mul_left_eq_self]

theorem typical (r : Fin n) (hz : OnSphere z) :
    ∀ᵐ V ∂haar n, rotate V z ∈ regularSphere n := by
  rw [← Spherical.section_spec r hz]
  let W := Spherical.sectionFrame r z
  have h := Doob.regular_volume r.pos
  rw [← Metric.column_law r,← Measure.IsMulRightInvariant.map_mul_right_eq_self (μ := haar n) W,
    Measure.map_map (Metric.column_cont r).measurable (measurable_mul_const _)] at h
  exact (ae_map_iff ((Metric.column_cont r).measurable.comp
    (measurable_mul_const W)).aemeasurable Doob.regular_meas).mp h

theorem pair (hn : 0 < n) (hz : OnSphere z) (hw : OnSphere w) :
    ∃ V : Frame n, rotate V z ∈ regularSphere n ∧ rotate V w ∈ regularSphere n :=
  ((typical ⟨0,hn⟩ hz).and (typical ⟨0,hn⟩ hw)).exists


set_option maxHeartbeats 650000 in
theorem rotated_start (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 k} {U : ℝ → Γ → Frame n}
    (q : Spherical.Driver b Q 𝒢 U) (r : Fin n) (W : Frame n)
    (hz : rotate V (Metric.column r W) ∈ regularSphere n) :
    Q.map (lifted r W U t) = (normalized n).withDensity
      (Doob.density b t (rotate V (Metric.column r W)) ∘ rotate V) := by
  let Z := lifted r (V*W) U
  let v := rotate V (Metric.column r W)
  have he : Z 0 =ᵐ[Q] fun _ => v := by
    filter_upwards [q.init] with x hx
    simp only [Z,lifted,hx,mul_one,v,rotate_column]
  have p := q.lifted_diffusion r (V*W)
  have h := Doob.propagate hn hb p.toMoments le_rfl ht.le
    (A := univ) MeasurableSet.univ (he.mono fun x hx => by change Z 0 x ∈ _; rw [hx];exact hz)
  rw [Measure.restrict_univ,zero_add,Measure.map_congr he,Measure.map_const,
    measure_univ,one_smul] at h
  have H : Q.map (Z t) = (normalized n).withDensity (Doob.density b t v) := by
    refine h.trans ((Measure.dirac_bind (Doob.stepKernel hn b t).measurable v).trans ?_)
    change Doob.transition b t v = _
    rw [Doob.transition,ite_eq_left ⟨ht,hz⟩]
  have hZ : (rotate V⁻¹) ∘ Z t = lifted r W U t := by
    funext y
    simp only [Function.comp_apply,Z,lifted,rotate_column,← mul_assoc,inv_mul_cancel,one_mul]
  rw [← hZ,← Measure.map_map (rotate_cont _).measurable (p.meas ht.le),H]
  ext E hE
  rw [Measure.map_apply (rotate_cont _).measurable hE,withDensity_apply _
    ((rotate_cont _).measurable hE),withDensity_apply _ hE,← lintegral_indicator
      ((rotate_cont _).measurable hE),← lintegral_indicator hE]
  have hm : Measurable (Doob.density b t v) :=
    (Doob.density_meas r.pos b t).of_uncurry_left
  conv_lhs => rw [← preserves r V]
  rw [lintegral_map (hm.indicator ((rotate_cont _).measurable hE)) (rotate_cont _).measurable]
  change _ = ∫⁻ y, E.indicator (Doob.density b t v ∘ rotate V) y ∂normalized n
  apply lintegral_congr
  intro x
  have he : rotate V x ∈ rotate V⁻¹ ⁻¹' E ↔ x ∈ E := by
    change rotate V⁻¹ (rotate V x) ∈ E ↔ _
    rw [rotate_mul,inv_mul_cancel,rotate_one]
  by_cases hx : x ∈ E
  · rw [indicator_of_mem (he.mpr hx),indicator_of_mem hx];rfl
  rw [indicator_of_notMem (mt he.mp hx),indicator_of_notMem hx]

end FlagAreas.GlobalHeat
