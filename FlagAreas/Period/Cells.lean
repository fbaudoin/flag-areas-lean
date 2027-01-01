module

public import FlagAreas.Period.Characters

/-! Disjoint half-open translates of the centered unit cube. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Period

variable {n : ℕ} {x y : Coord n} {b t : ℝ}

scoped instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

scoped instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

scoped instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def corner (n : ℕ) : Coord n := fun _ => -(1/2)

def cell (k : WindingIndex n) :=
  {v : Coord n | ∀ i, v i - grid k i ∈ Ioc (corner n i) (corner n i + 1)}

theorem cell_meas (k : WindingIndex n) : MeasurableSet (cell k) := by
  simp only [cell,ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i |>.sub measurable_const) measurableSet_Ioc

def index (x : Coord n) : WindingIndex n := fun i => ⌈x i - 1/2⌉

theorem mem_cell (k : WindingIndex n) (x : Coord n) : x ∈ cell k ↔ index x = k := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  simp only [index,Int.ceil_eq_iff,mem_Ioc,corner,grid]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem cells_disjoint : Pairwise (Function.onFun Disjoint (cell (n := n))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  exact hij (((mem_cell i x).mp hi).symm.trans ((mem_cell j x).mp hj))

theorem cells_cover (n : ℕ) : ⋃ k : WindingIndex n, cell k = univ := by
  exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨index x,(mem_cell _ x).mpr rfl⟩

def repr (u : Torus n) : Coord n := (measurableEquivPiIoc (corner n) u).val

theorem repr_meas (n : ℕ) : Measurable (repr (n := n)) :=
  measurable_subtypeVal.comp (measurableEquivPiIoc (corner n)).measurable

@[simp] theorem wrap_repr (u : Torus n) : wrap (repr u) = u :=
  (measurableEquivPiIoc (corner n)).symm_apply_apply u

theorem repr_wrap {v : Coord n} (h : ∀ i, v i ∈ Ioc (corner n i) (corner n i+1)) :
    repr (wrap v) = v :=
  congrArg Subtype.val ((measurableEquivPiIoc (corner n)).apply_symm_apply ⟨v,h⟩)

theorem wrap_add (v w : Coord n) : wrap (v+w) = wrap v + wrap w := rfl

theorem wrap_grid (k : WindingIndex n) : wrap (grid k) = 0 := by
  funext i
  change ((↑(k i) : ℝ) : AddCircle (1:ℝ)) = 0
  simp

theorem repr_index (v : Coord n) : repr (wrap v) + grid (index v) = v := by
  have H := repr_wrap (v := v - grid (index v)) ((mem_cell _ v).mpr rfl)
  have he : wrap (v - grid (index v)) = wrap v - wrap (grid (index v)) := rfl
  rw [he,wrap_grid,sub_zero] at H
  rw [H,sub_add_cancel]

theorem cell_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : WindingIndex n) (f : Coord n → E) :
    ∫ u : Torus n, f (repr u + grid k) = ∫ x in cell k, f x := by
  erw [integral_preimage (fun u => f (repr u + grid k)) (corner n)]
  have he : (fun x => x + grid k) ⁻¹' cell k =
      {v : Coord n | ∀ i, v i ∈ Ioc (corner n i) (corner n i+1)} := by
    ext x
    simp [cell]
  have H := (measurePreserving_add_right volume (grid k)).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (grid k)).measurableEmbedding f (cell k)
  rw [he] at H
  refine Eq.trans ?_ H
  refine setIntegral_congr_fun (MeasurableSet.univ_pi' fun i => measurableSet_Ioc) ?_
  intro v hv
  change f (repr (wrap v) + grid k) = _
  rw [repr_wrap hv]

theorem unfold_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Coord n → E} (hf : Integrable f) :
    HasSum (fun k : WindingIndex n => ∫ u : Torus n, f (repr u + grid k)) (∫ x, f x) := by
  simp_rw [cell_integral]
  simpa [cells_cover] using hasSum_integral_iUnion cell_meas cells_disjoint hf.integrableOn

end FlagAreas.Period
