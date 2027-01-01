module

public import FlagAreas.Projective.Generator
public import FlagAreas.Projective.Metric

/-! The mixed coefficient tensor is the inverse Hermitian Fubini–Study metric. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Projective

variable {n : ℕ} {r : Fin n} {U : Frame n} {A D : Mat n}

def denominator (r : Fin n) (z : Row n) := 1 + ∑ l ∈ Finset.univ.erase r, ‖z l‖^2

def gram (r : Fin n) (z : Row n) (i j : Fin n) : ℂ :=
  let d : ℂ := denominator r z
  ((if i = j then 1 else 0) - z i * conj (z j) / d) / d

theorem form (r : Fin n) (z v : Row n) :
    (↑(fs r z v) : ℂ) = ∑ i ∈ Finset.univ.erase r, ∑ j ∈ Finset.univ.erase r,
      conj (v i) * gram r z i j * v j := by
  let S := Finset.univ.erase r
  let d : ℂ := denominator r z
  have K (a : ℂ) : (↑(‖a‖^2) : ℂ) = conj a * a := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  have H (i j : Fin n) : conj (v i) * gram r z i j * v j =
      (if j = i then conj (v i) * v i / d else 0) -
        (conj (v i) * z i / d) * (conj (z j) * v j / d) := by
    unfold gram
    dsimp only [d]
    by_cases h : j = i
    · subst j; simp only [ite_true]; ring
    simp only [h,Ne.symm h,ite_false]
    ring
  have e : fs r z v = (1 / denominator r z) * (∑ i ∈ S, ‖v i‖^2) -
      ‖((1 / denominator r z : ℝ) : ℂ) * ∑ i ∈ S, conj (z i) * v i‖^2 := rfl
  rw [e,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sum,K]
  simp_rw [H,Finset.sum_sub_distrib,Finset.sum_ite_eq',← Finset.mul_sum,
    ← Finset.sum_mul]
  have E : (∑ i ∈ S, if i ∈ S then conj (v i) * v i / d else 0) =
      ∑ i ∈ S, conj (v i) * v i / d := Finset.sum_congr rfl fun _ hi => ite_eq_left hi
  change _ = (∑ i ∈ S, if i ∈ S then conj (v i) * v i / d else 0) - _
  rw [E]
  simp only [K,map_mul,map_sum,map_div₀,map_one,Complex.conj_ofReal,starRingEnd_self_apply,
    ← Finset.sum_div,Complex.ofReal_div,Complex.ofReal_one,d,S,mul_comm (z _) (conj (v _))]
  ring

theorem inverse_gram (z : Row n) {i j : Fin n} (hi : i ≠ r) (hj : j ≠ r) :
    (∑ k ∈ Finset.univ.erase r, inverse r z i k * gram r z k j) =
      if i = j then 1 else 0 := by
  let S := Finset.univ.erase r
  let d : ℂ := denominator r z
  have hd : d ≠ 0 := by unfold d denominator; positivity
  have H (k) (hk : k ∈ S) : inverse r z i k * gram r z k j =
      (if k = i then (if i = j then 1 else 0) - z i * conj (z j) / d else 0) +
      (if k = j then z i * conj (z j) else 0) -
      z i * conj (z j) / d * (↑(‖z k‖^2) : ℂ) := by
    have e : k ≠ r := (Finset.mem_erase.mp hk).1
    have g : inverse r z i k = d * ((if i = k then 1 else 0) + z i * conj (z k)) := by
      simp [inverse,hi,e,d,denominator]
    rw [g,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
    change d * _ * ((_ - _ / d) / d) = _
    split_ifs
    all_goals subst_vars
    all_goals try contradiction
    all_goals field_simp
    all_goals ring
  rw [Finset.sum_congr rfl H,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.sum_ite_eq',ite_eq_left (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩),
    ite_eq_left (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩),← Finset.mul_sum,← Complex.ofReal_sum]
  have E : (↑(∑ k ∈ S, ‖z k‖^2) : ℂ) = d-1 := by simp [S,d,denominator]
  rw [E]
  field_simp
  ring

end FlagAreas.Projective
