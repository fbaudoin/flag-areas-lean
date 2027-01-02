module

public import FlagAreas.Atlas.Straighten
public import FlagAreas.Normal.Action

/-! A local section of the quotient by column phases, expressed in projectors. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Atlas

variable {n : ℕ} {A B : Mat n}

open FlagAreas.Normal
variable {U V : Frame n} {W : FullFlag n} {x : Space n}


def good (n : ℕ) := {W : FullFlag n | ∀ j, 0 < W.weights j j}

theorem good_open (n : ℕ) : IsOpen (good n) := by
  simp only [good,ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (weight_cont j j)

theorem good_flag (U : Frame n) : flag U ∈ good n ↔ ∀ j, U j j ≠ 0 := by
  simp [good,flag_weights,weights,sq_pos_iff]

def pack (n : ℕ) : (Fin n → Fin n → ℂ) →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap { toFun := Matrix.of, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

def align (A : Mat n) : Mat n :=
  Matrix.of fun i j => A i j * conj (A j j) / (‖A j j‖ : ℂ)

def sectionAt (W : FullFlag n) : Mat n :=
  Matrix.of fun i j => projectors W j (i,j) / (Real.sqrt (W.weights j j) : ℂ)

theorem section_flag (U : Frame n) : sectionAt (flag U) = align U := by
  ext i j
  simp [sectionAt,projectors_flag,Affine.probe,flag_weights,weights,Real.sqrt_sq,align]

def unpack (n : ℕ) : Mat n → Fin n → Fin n → ℂ := fun A => A

theorem section_cont : ContinuousOn (sectionAt (n := n)) (good n) := by
  refine (pack n).continuous.comp_continuousOn (f := unpack n ∘ sectionAt) (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_)
  have hc : Continuous (fun W : FullFlag n => projectors W j (i,j)) :=
    (continuous_apply _).comp ((continuous_apply _).comp (embedding n).continuous)
  exact hc.continuousOn.div (Complex.continuous_ofReal.comp
    (weight_cont j j).sqrt).continuousOn (fun W h => Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (h j)).ne')

theorem align_diag (A : Mat n) (j : Fin n) : align A j j = (‖A j j‖ : ℂ) := by
  simp only [align,of_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  by_cases h : A j j = 0
  · simp [h]
  rw [sq,mul_div_cancel_right₀ _ (by simp [h])]

theorem aligned_frame (h : flag U ∈ good n) :
    ∃ V : Frame n, (V : Mat n) = align U ∧ flag U = flag V := by
  have hn := (good_flag U).mp h
  let d (j : Fin n) := conj (U j j) / (‖U j j‖ : ℂ)
  have hd (j) : ‖d j‖ = 1 := by simp [d,div_self (norm_ne_zero_iff.mpr (hn j))]
  let z : Torus n := fun j => ⟨d j,mem_sphere_zero_iff_norm.mpr (hd j)⟩
  refine ⟨U * phaseMatrix z,?_,(flag_eq_iff _ _).mpr ((samePhases_iff _ _).mpr ⟨z,rfl⟩)⟩
  change (U : Mat n) * Matrix.diagonal d = align U
  ext i j
  rw [mul_diagonal]
  simp [d,align,mul_div_assoc]



theorem align_smooth (h : ∀ j, A j j ≠ 0) : ContDiffAt ℝ ω align A := by
  refine (pack n).contDiff.contDiffAt.comp A (contDiffAt_pi.mpr fun i =>
    contDiffAt_pi.mpr fun j => ?_)
  have E (i j : Fin n) : ContDiffAt ℝ ω (fun M : Mat n => M i j) A :=
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.contDiffAt
  have H := Complex.ofRealCLM.contDiff.contDiffAt.comp A ((E j j).norm ℝ (h j))
  change ContDiffAt ℝ ω (fun M : Mat n => M i j * conj (M j j) / (‖M j j‖ : ℂ)) A
  simp only [div_eq_mul_inv]
  exact ((E i j).mul (Complex.conjCLE.contDiff.contDiffAt.comp A (E j j))).mul (H.inv
    (by simp [h j]))

theorem align_eq (h : ∀ j, (A j j).im = 0) (hp : ∀ j, 0 < (A j j).re) :
    align A = A := by
  ext i j
  have he : A j j = ((A j j).re : ℂ) := Complex.ext rfl (h j)
  simp only [align,of_apply]
  rw [he,Complex.conj_ofReal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (hp j)]
  exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (hp j).ne')

end FlagAreas.Atlas
