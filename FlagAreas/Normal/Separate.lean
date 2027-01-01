module

public import FlagAreas.Normal.Weak
public import FlagAreas.Affine.Compare

/-! Squared distance between ordered line projectors separates flag orbits. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

open FlagAreas.Affine

theorem probe_injective {U V : Frame n} (h : ∀ r : Fin n, probe r U = probe r V) :
    flag U = flag V := by
  have E (i j k : Fin n) : U i j * conj (U k j) = V i j * conj (V k j) :=
    congrFun (h k) (i,j)
  have ex (j : Fin n) : ∃ k, U k j ≠ 0 := by
    by_contra! he
    have H := column_norm U j
    simp [he] at H
  choose r hr using ex
  have hn (j : Fin n) : ‖U (r j) j‖ = ‖V (r j) j‖ := by
    have H := congrArg norm (E (r j) j (r j))
    simp only [norm_mul,Complex.norm_conj] at H
    nlinarith [norm_nonneg (U (r j) j),norm_nonneg (V (r j) j)]
  have hv (j : Fin n) : V (r j) j ≠ 0 := norm_ne_zero_iff.mp
    ((hn j) ▸ (norm_ne_zero_iff.mpr (hr j)))
  refine (flag_eq_iff _ _).mpr ⟨fun j => conj (U (r j) j) / conj (V (r j) j),?_,?_⟩
  · intro j
    rw [norm_div,Complex.norm_conj,Complex.norm_conj,hn,div_self (norm_ne_zero_iff.mpr (hv j))]
  intro i j
  rw [← mul_div_assoc,eq_div_iff (by simpa using hv j)]
  exact (E i j (r j)).symm

def gap (U : Frame n) (M : Mat n) :=
  ∑ r, ∑ p, ‖probe r M p - probe r U p‖^2

theorem gap_smooth (U : Frame n) : ContDiff ℝ 2 (gap U) :=
  ContDiff.sum fun r _ => ContDiff.sum fun p _ =>
    (((contDiff_pi.mp (probe_smooth r)) p).sub contDiff_const).norm_sq ℝ

theorem gap_eq (U : Frame n) {V W : Frame n} (h : flag V = flag W) :
    gap U V = gap U W := by simp only [gap,probe_eq _ h]

@[simp] theorem gap_self (U : Frame n) : gap U U = 0 := by simp [gap]

theorem gap_zero (U V : Frame n) (h : gap U V = 0) : flag V = flag U := by
  apply probe_injective
  intro r; funext p
  have H := (Finset.sum_eq_zero_iff_of_nonneg
    (fun r _ => Finset.sum_nonneg fun p _ => sq_nonneg _)).mp h r (Finset.mem_univ _)
  have K := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp H p (Finset.mem_univ _)
  simpa [sub_eq_zero] using K

end FlagAreas.Normal
