module

public import FlagAreas.Transport.Overlap

/-! A measurable frame for every flag, using a separate pivot in each column. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Transport

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

def unit (z : ℂ) : Circle := Circle.exp z.arg

theorem unit_mul (z : ℂ) : (‖z‖ : ℂ) * unit z = z := by
  rw [unit,Circle.coe_exp,Complex.norm_mul_exp_arg_mul_I]

theorem unit_eq {z : ℂ} (hz : z ≠ 0) : (unit z : ℂ) = z / ‖z‖ := by
  rw [eq_div_iff (by exact_mod_cast norm_ne_zero_iff.mpr hz),mul_comm,unit_mul]

variable [NeZero n]

def positive (j : Fin n) (k : ℕ) (W : FullFlag n) :=
  0 < W.weights (Fin.ofNat n k) j

theorem some_positive (j : Fin n) (W : FullFlag n) : ∃ k, positive j k W := by
  obtain ⟨U,rfl⟩ := flag_surjective W
  by_contra! h
  have he (r : Fin n) : ‖U r j‖ ^ 2 = 0 := by
    have H := h r.val
    simp [positive,flag_weights,weights,Fin.ofNat,Nat.mod_eq_of_lt r.isLt] at H
    simp [H]
  have := column_norm U j
  simp [he] at this

open scoped Classical in
def pivot (W : FullFlag n) (j : Fin n) := Fin.ofNat n (Nat.find (some_positive j W))

theorem pivot_ne (W : FullFlag n) (j : Fin n) :
    Normal.rep W (pivot W j) j ≠ 0 := by
  classical
  have hp : 0 < W.weights (pivot W j) j := Nat.find_spec (some_positive j W)
  have H := flag_weights (Normal.rep W) (pivot W j)
  rw [Normal.flag_rep] at H
  rw [H] at hp
  intro hz
  simp [weights,hz] at hp

def choose (W : FullFlag n) :=
  Normal.rep W * phaseMatrix (fun j => unit (conj (Normal.rep W (pivot W j) j)))

@[simp] theorem flag_choose (W : FullFlag n) : flag (choose W) = W := by
  rw [choose,Symmetry.flag_phase,Normal.flag_rep]

theorem choose_entry (W : FullFlag n) (i j : Fin n) :
    choose W i j = Normal.projectors W (pivot W j) (i,j) /
      ↑(Real.sqrt (W.weights (pivot W j) j)) := by
  have H := flag_weights (Normal.rep W) (pivot W j)
  rw [Normal.flag_rep] at H
  rw [choose,rotate_entry,unit_eq (by simpa using pivot_ne W j),H]
  simp [Normal.projectors,Affine.probe,weights,mul_div_assoc]

theorem choose_meas (n : ℕ) [NeZero n] : Measurable (choose (n := n)) := by
  classical
  apply (Normal.entry_embedding n).measurable_comp_iff.mp
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  change Measurable (fun W : FullFlag n => choose W i j)
  simp_rw [choose_entry]
  let f (k : ℕ) (W : FullFlag n) := Normal.projectors W (Fin.ofNat n k) (i,j) /
    ↑(Real.sqrt (W.weights (Fin.ofNat n k) j))
  apply Measurable.find (f := f) (p := positive j) _ _ (some_positive j)
  · intro k
    exact ((continuous_apply (i,j)).comp ((continuous_apply (Fin.ofNat n k)).comp
      (Normal.embedding n).continuous)).measurable.div
        ((Normal.weight_cont _ _).sqrt.measurable.complex_ofReal)
  intro k
  exact measurableSet_lt measurable_const (Normal.weight_cont _ _).measurable

end FlagAreas.Transport
