module

public import FlagAreas.Normal.Topology
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Quadratic coordinates straightening the unitary constraint at the identity. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Atlas

variable {n : ℕ} {A B : Mat n}


def straighten (A : Mat n) := A + (1/2 : ℝ) • (Aᴴ * A)

@[simp] theorem straighten_zero : straighten (0 : Mat n) = 0 := by simp [straighten]



theorem straighten_smooth (n : ℕ) : ContDiff ℝ ω (straighten (n := n)) :=
  contDiff_id.add ((contDiff_const (c := (1/2:ℝ))).smul
    ((starL' ℝ (A := Mat n)).contDiff.mul contDiff_id))

theorem straighten_deriv (n : ℕ) :
    HasFDerivAt straighten ((ContinuousLinearEquiv.refl ℝ (Mat n)) : Mat n →L[ℝ] Mat n) 0 := by
  have H := hasFDerivAt_id (𝕜 := ℝ) (0 : Mat n)
  have G := (starL' ℝ (A := Mat n)).hasFDerivAt (x := 0)
  have h := H.add ((G.mul' H).const_smul (1/2 : ℝ))
  have hz : (starL' ℝ (A := Mat n)) (0 : Mat n) = 0 := map_zero _
  erw [hz] at h
  convert h using 1
  · rfl
  · ext x i j
    change x i j = (x + (1/2:ℝ) • ((0 : Mat n) * x + xᴴ * 0)) i j
    simp

theorem straighten_sum (A : Mat n) :
    (straighten A)ᴴ + straighten A = (1+A)ᴴ * (1+A) - 1 := by
  simp only [straighten,conjTranspose_add,conjTranspose_smul,star_trivial,conjTranspose_mul,
    conjTranspose_conjTranspose,conjTranspose_one,add_mul,mul_add,mul_one,one_mul]
  module

theorem straighten_skew (A : Mat n) :
    Skew (straighten A) ↔ 1+A ∈ unitaryGroup (Fin n) ℂ := by
  rw [Skew,← add_eq_zero_iff_eq_neg,straighten_sum,sub_eq_zero,mem_unitaryGroup_iff']
  rfl

def patch (n : ℕ) : OpenPartialHomeomorph (Mat n) (Mat n) :=
  (straighten_smooth n).contDiffAt.toOpenPartialHomeomorph
    straighten (straighten_deriv n) (by simp)

theorem origin (n : ℕ) : (0 : Mat n) ∈ (patch n).source :=
  (straighten_smooth n).contDiffAt.mem_toOpenPartialHomeomorph_source
    (straighten_deriv n) (by simp)

theorem inverse_smooth (n : ℕ) :
    ContDiffAt ℝ ω (patch n).symm (0 : Mat n) := by
  have H := (straighten_smooth n).contDiffAt.to_localInverse (straighten_deriv n) (by simp)
  rw [straighten_zero] at H
  exact H


@[simp] theorem patch_apply (A : Mat n) : patch n A = straighten A := rfl

@[simp] theorem inverse_zero : (patch n).symm (0 : Mat n) = 0 := by
  simpa using (patch n).left_inv (origin n)

theorem origin_target (n : ℕ) : (0 : Mat n) ∈ (patch n).target := by
  simpa using (patch n).map_source (origin n)

def model (n : ℕ) : Submodule ℝ (Mat n) where
  carrier := {A | Skew A ∧ Horizontal A}
  zero_mem' := by simp [Skew,Horizontal]
  add_mem' := by
    rintro A B ⟨ha,ha'⟩ ⟨hb,hb'⟩
    unfold Skew at ha hb
    exact ⟨by simp [Skew,conjTranspose_add,ha,hb,add_comm],
      fun j => by simp [ha' j,hb' j]⟩
  smul_mem' := by
    rintro c A ⟨ha,ha'⟩
    unfold Skew at ha
    exact ⟨by simp [Skew,conjTranspose_smul,ha],fun j => by simp [ha' j]⟩

abbrev Space (n : ℕ) := ↥(model n)



def project (n : ℕ) : Mat n →L[ℝ] Space n :=
  (model n).subtype.leftInverse.toContinuousLinearMap

@[simp] theorem project_val (x : Space n) : project n x = x :=
  LinearMap.leftInverse_apply_of_inj (model n).ker_subtype x

theorem project_eq (h : A ∈ model n) : (project n A : Mat n) = A := by
  exact congrArg Subtype.val (project_val (⟨A,h⟩ : Space n))

theorem skew_val (x : Space n) : Skew (x : Mat n) := x.property.1

theorem horiz_val (x : Space n) : Horizontal (x : Mat n) := x.property.2


theorem straighten_unitary (h : A ∈ unitaryGroup (Fin n) ℂ) :
    straighten (A - 1) = (1/2 : ℝ) • (A - Aᴴ) := by
  have H : Aᴴ * A = 1 := mem_unitaryGroup_iff'.mp h
  simp only [straighten,conjTranspose_sub,conjTranspose_one,sub_mul,mul_sub,H,mul_one,one_mul]
  module

theorem horizontal_iff (h : A ∈ unitaryGroup (Fin n) ℂ) :
    Horizontal (straighten (A - 1)) ↔ ∀ j, (A j j).im = 0 := by
  rw [straighten_unitary h]
  unfold Horizontal
  apply forall_congr'
  intro j
  simp [sub_eq_zero,Complex.ext_iff]
  constructor <;> intro H <;> linarith

end FlagAreas.Atlas
