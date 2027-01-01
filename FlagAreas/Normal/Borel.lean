module

public import FlagAreas.Normal.Topology
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The quotient measurable space is exactly the Borel space of the projector topology. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

scoped instance flagCountable (n : ℕ) : SecondCountableTopology (FullFlag n) :=
  (embedding n).secondCountableTopology

scoped instance flagBorel (n : ℕ) : BorelSpace (FullFlag n) := by
  constructor
  change MeasurableSpace.map flag (MeasurableSpace.comap Symmetry.entries inferInstance) =
    borel (FullFlag n)
  rw [(entry_embedding n).comap_eq]
  have hfc (E : Type) [MetricSpace E] [CompactSpace E] : PolishSpace E := inferInstance
  have hc : CompactSpace (Frame n) := inferInstance
  have : PolishSpace (Frame n) := @hfc (Frame n) inferInstance hc
  exact (flag_continuous n).map_eq_borel flag_surjective

theorem projectors_embedding (n : ℕ) : MeasurableEmbedding (projectors (n := n)) :=
  ((embedding n).continuous.isClosedEmbedding (injective n)).measurableEmbedding

end FlagAreas.Normal
