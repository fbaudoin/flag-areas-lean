module

public import FlagAreas.Atlas.Manifold

/-! Independent real parameters of a flag chart. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Atlas

variable {n : ℕ} {A B : Mat n}

open FlagAreas.Normal
variable {U V : Frame n} {W : FullFlag n} {x : Space n}


abbrev Off (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

def entries (x : Space n) (p : Off n) :=
  metric (x : Mat n) (direction p.val.1 p.val.2)

def coefficients (a : Off n → ℝ) (i j : Fin n) : ℝ :=
  if h : i ≠ j then a ⟨(i,j),h⟩ else 0

def assemble (a : Off n → ℝ) : Space n :=
  ⟨combine (coefficients a),combine_skew _,(Geometry.horizontal_iff (combine_skew _)).mpr
    (by
      intro i
      rw [← show direction i i = vertical i from by simp [direction],metric_combine_direction]
      simp [coefficients])⟩

theorem entries_assemble (a : Off n → ℝ) : entries (assemble a) = a := by
  funext p
  simp [entries,assemble,metric_combine_direction,coefficients,p.property]

theorem assemble_entries (x : Space n) : assemble (entries x) = x := by
  have H : coefficients (entries x) = fun i j => metric (x : Mat n) (direction i j) := by
    funext i j
    by_cases h : i = j
    · subst j
      have hh := (Geometry.horizontal_iff (skew_val x)).mp (horiz_val x) i
      simp [coefficients,direction,hh]
    simp [coefficients,h,entries]
  apply Subtype.ext
  exact (congrArg combine H).trans (expansion (skew_val x))

def parameters (n : ℕ) : Space n ≃ₗ[ℝ] (Off n → ℝ) where
  toFun := entries
  invFun := assemble
  left_inv := assemble_entries
  right_inv := entries_assemble
  map_add' x y := by
    funext p
    simp [entries,metric,Matrix.add_mul]
    ring
  map_smul' c x := by
    funext p
    simp [entries,metric]
    ring



theorem card_off (n : ℕ) : Fintype.card (Off n) = n * (n-1) := by
  let e : {p : Fin n × Fin n // p.1 = p.2} ≃ Fin n :=
    ⟨fun p => p.1.1,fun i => ⟨(i,i),rfl⟩,fun p => Subtype.ext (Prod.ext rfl p.2),fun _ => rfl⟩
  have H := Fintype.card_subtype_compl (fun p : Fin n × Fin n => p.1 = p.2)
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin] at H
  rw [Nat.mul_sub,Nat.mul_one]
  exact H

theorem dimension (n : ℕ) : Module.finrank ℝ (Space n) = n * (n-1) := by
  rw [(parameters n).finrank_eq,Module.finrank_pi,card_off]



theorem metric_parameters (x y : Space n) :
    metric (x : Mat n) (y : Mat n) = ∑ p, parameters n x p * parameters n y p := by
  let f (p : Fin n × Fin n) :=
    metric (x : Mat n) (direction p.1 p.2) * metric (y : Mat n) (direction p.1 p.2)
  have he : metric (x : Mat n) (y : Mat n) = ∑ p, f p := by
    conv_lhs => lhs;rw [← expansion (skew_val x)]
    rw [metric_combine,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold f metric
    rw [Matrix.trace_mul_comm (direction i j)]
  have H := Fintype.sum_subtype_add_sum_subtype (fun p : Fin n × Fin n => p.1 ≠ p.2) f
  have hz : ∑ p : {p : Fin n × Fin n // ¬ p.1 ≠ p.2}, f p = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨⟨i,j⟩,hp⟩ _
    have hij : i = j := not_not.mp hp
    subst j
    simp [f,direction,(Geometry.horizontal_iff (skew_val x)).mp (horiz_val x) i]
  rw [hz,add_zero] at H
  exact he.trans H.symm

end FlagAreas.Atlas
