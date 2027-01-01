module

public import FlagAreas.Normal.Volume

/-! The weak Laplace operator for the normal homogeneous metric on full flags. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

namespace Smooth

variable {f g : FullFlag n → ℂ}

def laplacian (h : Smooth f) (W : FullFlag n) := lap horizontalDir h.extensor (rep W)

def energy (h : Smooth f) (k : Smooth g) (W : FullFlag n) :=
  pairing horizontalDir h.extensor k.extensor (rep W)

theorem lap_flag_eq (h : Smooth f) (U : Frame n) :
    h.laplacian (flag U) = lap horizontalDir h.extensor U :=
  lap_flag h.regular h.basic (flag_rep _)

theorem lap_of_extension (h : Smooth f) (hf : ∀ U : Frame n, F U = f (flag U)) (U : Frame n) :
    h.laplacian (flag U) = 2 * matrixOperator direction F U := by
  rw [h.lap_flag_eq, lap_congr (G := F) (fun W => (h.eval W).trans (hf W).symm)]
  exact (lap_full (F := F) (fun V W he => by rw [hf V,hf W,he]) U).symm

theorem energy_flag (h : Smooth f) (k : Smooth g) (U : Frame n) :
    h.energy k (flag U) = pairing horizontalDir h.extensor k.extensor U :=
  pairing_flag h.regular k.regular h.basic k.basic (flag_rep _)

theorem lap_cont (h : Smooth f) :
    Continuous (fun U : Frame n => h.laplacian (flag U)) := by
  simp_rw [h.lap_flag_eq]
  exact continuous_const.mul (matrixOperator_continuous _ h.regular)

theorem energy_cont (h : Smooth f) (k : Smooth g) :
    Continuous (fun U : Frame n => h.energy k (flag U)) := by
  simp_rw [h.energy_flag k]
  exact pairing_cont _ h.regular k.regular

theorem integration_by_parts (h : Smooth f) (k : Smooth g) :
    (∫ W, f W * k.laplacian W ∂volume n) = -(∫ W, h.energy k W ∂volume n) := by
  rw [integral_flag (f := fun W => f W * k.laplacian W) (h.continuous.mul k.lap_cont),
    integral_flag (h.energy_cont k)]
  simp_rw [h.energy_flag k,k.lap_flag_eq,← h.eval]
  exact green _ horizontalDir_skew h.regular k.regular

theorem symmetric (h : Smooth f) (k : Smooth g) :
    (∫ W, f W * k.laplacian W ∂volume n) = ∫ W, g W * h.laplacian W ∂volume n := by
  rw [h.integration_by_parts k,k.integration_by_parts h]
  congr 1
  apply integral_congr_ae
  filter_upwards with W
  unfold energy pairing
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_comm]

end Smooth

/-- Weak Laplace equation for a continuous candidate on the quotient.
The pairing is the complex bilinear extension of the real metric. -/
structure Weak {f : FullFlag n → ℂ} (h : Smooth f) (L : FullFlag n → ℂ) : Prop where
  continuous : Continuous (fun U : Frame n => L (flag U))
  test : ∀ {g : FullFlag n → ℂ} (k : Smooth g),
    (∫ W, g W * L W ∂volume n) = -(∫ W, k.energy h W ∂volume n)

theorem weak {f : FullFlag n → ℂ} (h : Smooth f) : Weak h h.laplacian :=
  ⟨h.lap_cont,fun k => k.integration_by_parts h⟩

end FlagAreas.Normal
