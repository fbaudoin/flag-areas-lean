module

public import FlagAreas.Berger.Frame

/-! Horizontal unitary noise and a diagonal driver of arbitrary speed. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}

variable (b : ℝ) (i j : Fin n)

def basis (b : ℝ) (i j : Fin n) : Mat n :=
  if i = j then single i i (↑b * I) else direction i j

theorem basis_skew : Skew (basis b i j) := by
  by_cases h : i = j
  · subst j
    simp [Skew,basis,Matrix.single_neg]
  · simpa [basis,h] using direction_skew i j

theorem basis_sq :
    (basis b i j)^2 = (horizontalDir i j)^2 +
      if i = j then (-(b:ℂ)^2) • single i i 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [basis,horizontalDir,↓reduceIte,sq,zero_mul,zero_add,single_mul_single_same]
    rw [← sq,mul_pow,I_sq]
    simp [Matrix.single_neg,sq]
  · simp [basis,horizontalDir,h]

theorem basis_sum (n : ℕ) :
    (∑ i : Fin n, ∑ j, (basis b i j)^2) =
      (-(2 * ((n:ℂ)-1)) - (b:ℂ)^2) • (1 : Mat n) := by
  simp only [basis_sq,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,
    sum_horizontal_sq,← Finset.smul_sum,diagonal_sum]
  rw [← add_smul]; simp only [sub_eq_add_neg]

variable (v w : Row n) (r : Fin n)

theorem diag_entry : entry v r (basis b i i) = if i = r then v i * (↑b * I) else 0 := by
  simp [entry,basis,Matrix.single_apply,ite_and]

theorem products (g : ℂ → ℂ) (hg : g 0 = 0) :
    (∑ a, ∑ l, entry v r (basis b a l) * g (entry w r (basis b a l))) =
      (∑ a, ∑ l, horizontalNoise v r a l * g (horizontalNoise w r a l)) +
        v r * (↑b * I) * g (w r * (↑b * I)) := by
  have he (a l : Fin n) :
      entry v r (basis b a l) * g (entry w r (basis b a l)) =
        horizontalNoise v r a l * g (horizontalNoise w r a l) +
          if a = l then (if a = r then v r * (↑b * I) * g (w r * (↑b * I)) else 0)
          else 0 := by
    by_cases h : a = l
    · subst l
      rw [diag_entry,diag_entry]
      by_cases h : a = r <;> simp [h,horizontalNoise,horizontalDir,hg]
    · simp [basis,h,horizontalNoise,horizontalDir]
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,
    Finset.sum_ite_eq']

theorem berger_data (U : Frame n) :
    matrixData (moving (basis b) U) (U r) = rowModel (berger b) (U r) := by
  unfold matrixData rowModel
  congr 1
  · funext j
    change (matrixData (moving (basis b) U) (U r)).drift j = _
    rw [moving_drift]
    simp only [matrixData,basis_sum,map_smul,entry_one,smul_eq_mul]
    simp [berger,flipFrame]
    ring
  · funext j k
    simp only [moving,move_entry]
    have H := products b (flipFrame U j) (flipFrame U k) r id rfl
    simp only [id_eq,horizontal_mul,↓reduceIte] at H
    rw [H]
    simp [berger,delta,flipFrame]
    ring_nf
    simp [I_sq]
  · funext j k
    simp only [moving,move_entry]
    rw [products b _ _ r _ (map_zero _),horizontal_mul_conj]
    have he : ∑ s, flipFrame U j s * conj (flipFrame U k s) =
        if j = k then 1 else 0 := by
      have H := congrArg (fun M : Mat n => M j k)
        (Matrix.mem_unitaryGroup_iff.mp (flipFrame U).property)
      simpa [Matrix.mul_apply,Matrix.star_apply,Complex.star_def,Matrix.one_apply] using H
    rw [he]
    by_cases h : j = k <;> simp [h,berger,delta,flipFrame] <;> ring_nf <;> simp [I_sq]

end FlagAreas.Berger
