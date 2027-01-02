module

public import FlagAreas.Yor.Cells
public import FlagAreas.Doob.Transition

/-! Conditional atoms at every sheet above almost every sphere point. -/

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


variable [IsProbabilityMeasure P] [IsFiniteMeasure μ]

theorem conditional_cell (ref : Reference μ) (hn : 0 < n) (hz : ∀ i, z i ≠ 0)
    (hf : Measurable f) (hm : Measurable L)
    (hl : P.map L = ((law 0 μ).prod volume).withDensity f)
    {p : Row n → ℝ≥0∞} (hp : Measurable p)
    (hd : P.map (point z ∘ L) = (normalized n).withDensity p) :
    ∀ᵐ w ∂normalized n, ∀ k, p w * condDistrib L (point z ∘ L) P w (sector id k) =
      f (branch z k w) := by
  have := Doob.normalized_prob (n := n) hn
  have hM := (point_meas z).comp hm
  refine ae_all_iff.mpr fun k => ?_
  have hK := Kernel.measurable_coe (condDistrib L (point z ∘ L) P) (sector_meas measurable_id k)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hp.mul hK)
    (hf.comp (branch_meas z k)) fun s hs _ => ?_
  erw [← setLIntegral_withDensity_eq_setLIntegral_mul _ hp hK hs,← hd,
    Measure.restrict_map hM hs,lintegral_map hK hM,← withDensity_apply _ hs,
    ← cell_density ref hn hz hf hm hl k,Measure.map_apply hM hs,Measure.restrict_apply (hM hs)]
  exact setLIntegral_preimage_condDistrib hM hm.aemeasurable (sector_meas measurable_id k) hs

omit [IsFiniteMeasure μ] in
theorem fiber (ref : Reference μ) (hn : 0 < n) (hz : ∀ i, z i ≠ 0)
    (hm : Measurable L) (hl : P.map L = ((law 0 μ).prod volume).withDensity f) :
    ∀ᵐ w ∂P.map (point z ∘ L), ∀ᵐ a ∂condDistrib L (point z ∘ L) P w,
      project a = polar z w := by
  have := ref.probability 0 hn
  have hM := (point_meas z).comp hm
  have hs : MeasurableSet {u : Row n × Lift n | project u.2 = polar z u.1} :=
    measurableSet_eq_fun ((project_meas n).comp measurable_snd)
      ((Surface.polar_meas z).comp measurable_fst)
  rw [← Measure.ae_compProd_iff (p := fun u : Row n × Lift n => project u.2 = polar z u.1) hs,
    compProd_map_condDistrib hM.aemeasurable hm.aemeasurable]
  have hi : ∀ᵐ a ∂P.map L, inside a.1 := by
    rw [hl]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (Measure.quasiMeasurePreserving_fst.ae (ref.law_inside 0))
  apply (ae_map_iff (hM.prodMk hm).aemeasurable hs).mpr
  filter_upwards [(ae_map_iff hm.aemeasurable (measurable_fst inside_meas)).mp hi] with ω hw
  exact (Surface.polar_vector hz (project (L ω)) hw).symm


theorem atom_iff {a : Lift n} (ha : project a = polar z w) (k : WindingIndex n) :
    a ∈ sector id k ↔ a = branch z k w := by
  have he : a = branch z (index a.2) w := by
    refine Prod.ext (congrArg (@Prod.fst (Coord n) (Torus n)) ha) ?_
    change a.2 = Period.repr (polar z w).2 + grid (index a.2)
    rw [← ha]
    exact (repr_index a.2).symm
  change a.2 ∈ cell k ↔ _
  rw [mem_cell]
  constructor
  · intro h
    rwa [h] at he
  intro h
  have H := congrArg Prod.snd (he.symm.trans h)
  exact grid_inj n (congrArg radians (add_left_cancel
    (show Period.repr (polar z w).2 + grid (index a.2) =
      Period.repr (polar z w).2 + grid k from H)))

theorem atoms (ref : Reference μ) (hn : 0 < n) (hz : ∀ i, z i ≠ 0)
    (hf : Measurable f) (hm : Measurable L)
    (hl : P.map L = ((law 0 μ).prod volume).withDensity f)
    {p : Row n → ℝ≥0∞} (hp : Measurable p)
    (hd : P.map (point z ∘ L) = (normalized n).withDensity p) :
    ∀ᵐ w ∂normalized n, p w ≠ 0 → p w ≠ ∞ → ∀ k,
      condDistrib L (point z ∘ L) P w {branch z k w} = f (branch z k w) / p w := by
  have H := fiber ref hn hz hm hl
  rw [hd,ae_withDensity_iff hp] at H
  filter_upwards [H,conditional_cell ref hn hz hf hm hl hp hd] with w hw he h0 ht k
  have h : sector id k =ᵐ[condDistrib L (point z ∘ L) P w] {branch z k w} := by
    filter_upwards [hw h0] with a ha
    exact atom_iff ha k
  rw [← measure_congr h,← he k,mul_comm,div_eq_mul_inv,mul_assoc,
    ENNReal.mul_inv_cancel h0 ht,mul_one]

end FlagAreas.Yor
