module

public import FlagAreas.Projective.Lagrangian
public import FlagAreas.Unitary.Submersion

/-! Lagrangian tangent spaces in normalized column coordinates at every flag. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Projective

variable {n : ℕ} {r : Fin n} {U : Frame n} {A B D V W : Mat n}
open FlagAreas.Bundle (differential base)


open scoped ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold
open FlagAreas.Unitary (inverseH velocity velocity_eq inverseH_horizontal projectT fromH fromH_eq)
attribute [local instance high] Riemann.matrixTopology

/-- Each column is the orthogonal representative of a projective tangent vector. -/
def columns (U : Frame n) (v : Atlas.Tangent (flag U)) : Mat n :=
  velocity U (inverseH U v)

theorem entries (U : Frame n) (v : Atlas.Tangent (flag U)) :
    (U : Mat n)ᴴ * columns U v = (FlagAreas.Unitary.body U (inverseH U v) : Mat n) := by
  rw [columns,velocity_eq,← mul_assoc,
    show (U : Mat n)ᴴ * (U : Mat n) = 1 from Matrix.mem_unitaryGroup_iff'.mp U.property,one_mul]

theorem orthogonal_columns (U : Frame n) (v : Atlas.Tangent (flag U)) :
    Horizontal ((U : Mat n)ᴴ * columns U v) := by
  rw [entries]
  exact inverseH_horizontal U v

theorem image_iff (U : Frame n) (D : Mat n) :
    (∃ v : Atlas.Tangent (flag U), columns U v = D) ↔
      Skew ((U : Mat n)ᴴ * D) ∧ Horizontal ((U : Mat n)ᴴ * D) := by
  constructor
  · rintro ⟨v,rfl⟩
    rw [entries]
    exact ⟨(FlagAreas.Unitary.body U (inverseH U v)).property,inverseH_horizontal U v⟩
  rintro ⟨ha,hh⟩
  let x : Atlas.Space n := ⟨(U : Mat n)ᴴ * D,ha,hh⟩
  let v := projectT U (fromH U x)
  have he : fromH U x = inverseH U v :=
    (FlagAreas.Unitary.unique_lift U v).unique
      ⟨rfl,by rw [fromH_eq];exact hh⟩
      ⟨FlagAreas.Unitary.project_inverseH U v,inverseH_horizontal U v⟩
  refine ⟨v,?_⟩
  rw [columns,← he,velocity_eq,fromH_eq]
  change (U : Mat n) * ((U : Mat n)ᴴ * D) = _
  rw [← mul_assoc,show (U : Mat n) * (U : Mat n)ᴴ = 1 from
    Matrix.mem_unitaryGroup_iff.mp U.property,one_mul]

theorem pair_left (U : Frame n) (D W : Mat n) :
    (((U : Mat n)ᴴ * D)ᴴ * ((U : Mat n)ᴴ * W)) = Dᴴ * W := by
  rw [conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc,← mul_assoc (U : Mat n),
    show (U : Mat n) * (U : Mat n)ᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U.property,one_mul]

theorem global_lagrangian (U : Frame n) (h : Horizontal ((U : Mat n)ᴴ * D)) :
    (∃ v : Atlas.Tangent (flag U), columns U v = D) ↔
      ∀ w : Atlas.Tangent (flag U), (Dᴴ * columns U w).trace.im = 0 := by
  rw [image_iff]
  constructor
  · intro hd w
    rw [← pair_left U]
    exact skew_isotropic hd.1 ((image_iff U _).mp ⟨w,rfl⟩).1
  intro H
  refine ⟨orthogonal_skew h ?_,h⟩
  intro B hb hh
  have E : (U : Mat n)ᴴ * ((U : Mat n) * B) = B := by
    rw [← mul_assoc,show (U : Mat n)ᴴ * (U : Mat n) = 1 from
      Matrix.mem_unitaryGroup_iff'.mp U.property,one_mul]
  obtain ⟨v,hv⟩ := (image_iff U ((U : Mat n) * B)).mpr (by rw [E];exact ⟨hb,hh⟩)
  have K := H v
  rwa [hv,← pair_left U,E] at K

theorem line_derivative (U : Frame n) (v : Atlas.Tangent (flag U)) (j : Fin n) :
    Riemann.push j (flag U) v =
      fderiv ℝ (Riemann.tensor j) (U : Mat n) (columns U v) := by
  have H := FlagAreas.Unitary.push_flag j U (inverseH U v)
  rw [FlagAreas.Unitary.project_inverseH] at H
  exact H.trans (FlagAreas.Unitary.tensor_deriv j U (inverseH U v)).symm

theorem affine_pair (h : InChart U r) (v w : Atlas.Tangent (flag U)) (j : Fin n) :
    hermitian r (chart U r) (differential U r (columns U v))
      (differential U r (columns U w)) j =
      ((columns U v)ᴴ * columns U w) j j := by
  have hp (D : Mat n) (i : Fin n) : differential U r D r i = 0 := by
    simp [differential,pivot U r h]
  rw [hermitian_lift h (hp _) (hp _),← pair_left U (columns U v) (columns U w),
    entries,entries,columns,columns,velocity_eq,velocity_eq,
    left_inverse h (inverseH_horizontal U v),left_inverse h (inverseH_horizontal U w)]
end FlagAreas.Projective
