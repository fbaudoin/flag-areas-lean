module

public import FlagAreas.Normal.Unique
public import FlagAreas.Affine.Marginal

/-! Compact quotient topology via the ordered family of rank-one projectors. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

def projectors (W : FullFlag n) (r : Fin n) := Affine.probe r (rep W)

theorem projectors_flag (U : Frame n) (r : Fin n) :
    projectors (flag U) r = Affine.probe r U :=
  Affine.probe_eq r (flag_rep _)

theorem injective (n : ℕ) : Function.Injective (projectors (n := n)) := by
  intro V W h
  simpa only [flag_rep] using (probe_injective (U := rep V) (V := rep W) fun r => congrFun h r)

scoped instance flagTopology (n : ℕ) : TopologicalSpace (FullFlag n) :=
  TopologicalSpace.induced projectors inferInstance

theorem embedding (n : ℕ) : Topology.IsEmbedding (projectors (n := n)) :=
  (injective n).isEmbedding_induced

scoped instance flagHausdorff (n : ℕ) : T2Space (FullFlag n) := (embedding n).t2Space

theorem flag_continuous (n : ℕ) : Continuous (flag (n := n)) := by
  apply (embedding n).continuous_iff.mpr
  apply continuous_pi
  intro r
  simp only [Function.comp_apply,projectors_flag]
  exact (Affine.probe_smooth r).continuous.comp continuous_subtypeVal

theorem quotient_map (n : ℕ) : Topology.IsQuotientMap (flag (n := n)) :=
  .of_surjective_continuous flag_surjective (flag_continuous n)

scoped instance flagCompact (n : ℕ) : CompactSpace (FullFlag n) :=
  flag_surjective.compactSpace (flag_continuous n)

theorem weight_cont (r j : Fin n) : Continuous (fun W : FullFlag n => W.weights r j) := by
  apply (quotient_map n).continuous_iff.mpr
  simp only [Function.comp_def,flag_weights,weights]
  exact ((continuous_subtypeVal.matrix_elem r j).norm).pow 2

theorem coords_flag (r : Fin n) (U : Frame n) : Affine.coord r (flag U) = ratios r U := by
  funext p
  simp [Affine.coord,ratios,chart]

theorem coords_meas (r : Fin n) : Measurable (Affine.coord r) := by
  apply measurable
  simp only [coords_flag]
  exact Measurable.of_eval fun p => (continuous_subtypeVal.matrix_elem p.1 p.2).measurable.div
    (continuous_subtypeVal.matrix_elem r p.2).measurable

def interior (r : Fin n) := {W : FullFlag n | ∀ j, 0 < W.weights r j}

theorem in_chart (U : Frame n) (r : Fin n) : flag U ∈ interior r ↔ InChart U r := by
  simp only [interior,mem_ofPred,flag_weights]
  refine ⟨fun h j hj => ?_,fun h j => weight_pos U r h j⟩
  simpa [weights,hj] using h j

theorem coords_cont (r : Fin n) : ContinuousOn (Affine.coord r) (interior r) := by
  have E (W : FullFlag n) (h : W ∈ interior r) :
      Affine.coord r W = Affine.decode r (projectors W r) := by
    obtain ⟨U,rfl⟩ := flag_surjective W
    rw [coords_flag,projectors_flag,Affine.decode_probe r U ((in_chart U r).mp h)]
  refine ContinuousOn.congr ?_ E
  have hc (p : IndexPair n) : Continuous (fun W : FullFlag n => projectors W r p) :=
    (continuous_apply p).comp ((continuous_apply r).comp (embedding n).continuous)
  apply continuousOn_pi.mpr
  intro p
  refine (hc p).continuousOn.div (hc (r,p.2)).continuousOn ?_
  intro W h
  obtain ⟨U,rfl⟩ := flag_surjective W
  rw [projectors_flag]
  have hu := (in_chart U r).mp h p.2
  simp [Affine.probe,hu]

end FlagAreas.Normal
