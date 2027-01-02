module

public import FlagAreas.SkewProduct.Row

/-! Unitary motion with a separate speed on each torus direction. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open FlagAreas.SkewProduct FlagAreas.Symmetry FlagAreas.Uniqueness
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Speeds

variable {n : ℕ} {F : Mat n → ℂ}

/-- The noise on column i has speed c i. The speed √2 gives unitary Brownian
motion, and the speed zero gives horizontal motion. -/
def speedDir (c : Coord n) (i j : Fin n) : Mat n :=
  if i = j then single i i (↑(c i) * I) else direction i j

theorem speed_skew (c : Coord n) (i j : Fin n) : Skew (speedDir c i j) := by
  by_cases h : i = j
  · subst j
    simp [Skew,speedDir,Matrix.single_neg]
  · simpa [speedDir,h] using direction_skew i j

theorem speed_zero : speedDir (0 : Coord n) = horizontalDir := by
  funext i j
  by_cases h : i = j
  · subst j
    simp [speedDir,horizontalDir]
  · simp [speedDir,horizontalDir,h]

theorem speed_one (a : ℝ) : speedDir (fun _ : Fin 1 => a) = Berger.basis a := rfl

/-- The second derivative along one right-invariant direction. -/
def second (F : Mat n → ℂ) (U : Frame n) (H : Mat n) : ℂ :=
  deriv (deriv (fun s => F (flow U H s))) 0

theorem flow_scale (U : Frame n) (H : Mat n) (a s : ℝ) :
    flow U (a • H) s = flow U H (a * s) := by
  simp only [flow,smul_smul,mul_comm]

theorem twice_scale (g : ℝ → ℂ) (a : ℝ) :
    deriv (deriv (fun s => g (a * s))) 0 = (a:ℂ)^2 * deriv (deriv g) 0 := by
  have h : deriv (fun s => g (a * s)) = fun s => a • deriv g (a * s) :=
    funext fun s => deriv_comp_mul_left a g s
  rw [h]
  have k : deriv (fun s => a • deriv g (a * s)) 0 =
      a • deriv (fun s => deriv g (a * s)) 0 := deriv_const_smul_field a _
  rw [k,deriv_comp_mul_left a (deriv g) 0,mul_zero]
  simp only [Complex.real_smul]
  ring

theorem second_scale (F : Mat n → ℂ) (U : Frame n) (H : Mat n) (a : ℝ) :
    second F U (a • H) = (a:ℂ)^2 * second F U H := by
  unfold second
  simp_rw [flow_scale]
  exact twice_scale (fun s => F (flow U H s)) a

theorem second_zero (F : Mat n → ℂ) (U : Frame n) : second F U 0 = 0 := by
  simp [second,flow]

theorem scale_sq (a : ℝ) : ((a / Real.sqrt 2 : ℝ) : ℂ)^2 = (a:ℂ)^2 / 2 := by
  rw [← ofReal_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  ring

theorem diagonal_scale (i : Fin n) (a : ℝ) :
    (single i i (↑a * I) : Mat n) = (a / Real.sqrt 2) • vertical i := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  unfold vertical
  rw [Matrix.smul_single,Complex.real_smul]
  congr 1
  push_cast
  field_simp

theorem second_diagonal (F : Mat n → ℂ) (U : Frame n) (i : Fin n) (a : ℝ) :
    second F U (single i i (↑a * I)) = (a:ℂ)^2 * verticalPart i F U := by
  rw [diagonal_scale,second_scale,scale_sq]
  unfold verticalPart second
  ring

/-- The operator is the horizontal one plus the torus second derivatives. -/
theorem speed_op (c : Coord n) (F : Mat n → ℂ) (U : Frame n) :
    matrixOperator (speedDir c) F U =
      matrixOperator horizontalDir F U + ∑ i, (c i:ℂ)^2 / 2 * verticalPart i F U := by
  have E (i j : Fin n) : second F U (speedDir c i j) = second F U (horizontalDir i j) +
      if i = j then (c i:ℂ)^2 * verticalPart i F U else 0 := by
    by_cases h : i = j
    · subst j
      simp only [speedDir,horizontalDir,ite_true,second_diagonal,second_zero,zero_add]
    · simp only [speedDir,horizontalDir,h,ite_false,add_zero]
  change (∑ i, ∑ j, second F U (speedDir c i j)) / 2 =
    (∑ i, ∑ j, second F U (horizontalDir i j)) / 2 + _
  simp_rw [E,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [add_div]
  congr 1
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem speed_step (c : Coord n) (i : Fin n) (a : ℝ) (hi : c i = 0) (F : Mat n → ℂ)
    (U : Frame n) :
    matrixOperator (speedDir (Function.update c i a)) F U =
      matrixOperator (speedDir c) F U + (a:ℂ)^2 / 2 * verticalPart i F U := by
  rw [speed_op,speed_op,add_assoc]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => (c j:ℂ)^2 / 2 * verticalPart j F U) (Finset.mem_univ i)]
  simp only [Function.update_self,hi,ofReal_zero]
  have e : ∑ j ∈ Finset.univ.erase i,
      ((Function.update c i a j : ℝ):ℂ)^2 / 2 * verticalPart j F U =
      ∑ j ∈ Finset.univ.erase i, (c j:ℂ)^2 / 2 * verticalPart j F U :=
    Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [e]
  ring

theorem speed_translate (hf : ContDiff ℝ 2 F) (c : Coord n) (z : Torus n) (U : Frame n) :
    matrixOperator (speedDir c) (translate F (phaseMatrix z)) U =
      matrixOperator (speedDir c) F (U * phaseMatrix z) := by
  rw [speed_op,speed_op,horizontal_translate hf U z]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [vertical_translate hf]

theorem turn_speed (i : Fin n) (a : ℝ) (F : Mat n → ℂ) (U : Frame n) (V : Frame 1) :
    matrixOperator (speedDir (fun _ => a)) (F ∘ SkewProduct.insert i U) V =
      (a:ℂ)^2 / 2 * verticalPart i F (turn i U V) := by
  have h := turn_op (F := F) i U V
  rw [speed_op,Fin.sum_univ_one]
  have h0 : matrixOperator horizontalDir (F ∘ SkewProduct.insert i U) V = 0 := by
    have e : (horizontalDir (0 : Fin 1) 0 : Mat 1) = 0 := by simp [horizontalDir]
    change (∑ j : Fin 1, ∑ k : Fin 1, second (F ∘ SkewProduct.insert i U) V (horizontalDir j k)) / 2 = 0
    rw [Fin.sum_univ_one,Fin.sum_univ_one,e,second_zero,zero_div]
  have h1 : verticalPart (0 : Fin 1) (F ∘ SkewProduct.insert i U) V =
      verticalPart i F (turn i U V) := by
    rw [← h]
    simp only [matrixOperator,Fin.sum_univ_one,verticalPart,
      show direction (0 : Fin 1) 0 = vertical 0 by simp [direction]]
  rw [h0,zero_add,h1]

end FlagAreas.Speeds
