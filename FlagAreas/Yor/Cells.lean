module

public import FlagAreas.Surface.Main

/-! Disintegration into winding cells for arbitrary polar densities. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Yor

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge Spectral
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Ω → Lift n} {f : Lift n → ℝ≥0∞}


def point (z : Row n) (p : Lift n) := vector z (project p)

def branch (z : Row n) (k : WindingIndex n) (w : Row n) : Lift n :=
  (masses w,Period.repr (polar z w).2 + grid k)

theorem point_meas (z : Row n) : Measurable (point z) :=
  (Surface.vector_cont z).measurable.comp (project_meas n)

theorem branch_meas (z : Row n) (k : WindingIndex n) : Measurable (branch z k) :=
  (Surface.polar_meas z).fst.prodMk
    (((repr_meas n).comp (Surface.polar_meas z).snd).add measurable_const)

variable [IsFiniteMeasure μ]

theorem cell_density (ref : Reference μ) (hn : 0 < n) (hz : ∀ i, z i ≠ 0)
    (hf : Measurable f) (hm : Measurable L)
    (hl : P.map L = ((law 0 μ).prod volume).withDensity f) (k : WindingIndex n) :
    (P.restrict (sector L k)).map (point z ∘ L) =
      (normalized n).withDensity (f ∘ branch z k) := by
  have H := cell_law ref hn hf hm hl k
  have hmf : Measurable (fun p : Point n => f (p.1,Period.repr p.2 + grid k)) :=
    hf.comp (measurable_fst.prodMk (((repr_meas n).comp measurable_snd).add measurable_const))
  have h := congrArg (Measure.map (vector z)) H
  rw [Measure.map_map (Surface.vector_cont z).measurable ((project_meas n).comp hm),
    Surface.transport hn ref hz hmf] at h
  exact h

def total (z : Row n) (f : Lift n → ℝ≥0∞) (w : Row n) := ∑' k, f (branch z k w)

theorem total_meas (z : Row n) (hf : Measurable f) : Measurable (total z f) :=
  Measurable.tsum fun k => hf.comp (branch_meas z k)

theorem image (ref : Reference μ) (hn : 0 < n) (hz : ∀ i, z i ≠ 0)
    (hf : Measurable f) (hm : Measurable L)
    (hl : P.map L = ((law 0 μ).prod volume).withDensity f) :
    P.map (point z ∘ L) = (normalized n).withDensity (total z f) := by
  have hd : Pairwise (Function.onFun Disjoint (sector L)) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => disjoint_left.mp (cells_disjoint hij) hi hj
  have he : (⋃ k, sector L k) = univ :=
    eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨index (L ω).2,(mem_cell _ _).mpr rfl⟩
  have h := Measure.restrict_iUnion (μ := P) hd (sector_meas hm)
  rw [he,Measure.restrict_univ] at h
  rw [h,Measure.map_sum ((point_meas z).comp hm).aemeasurable]
  simp_rw [cell_density ref hn hz hf hm hl]
  rw [← withDensity_tsum (fun k => hf.comp (branch_meas z k))]
  exact congrArg (normalized n).withDensity (funext fun w => ENNReal.tsum_apply)

end FlagAreas.Yor
