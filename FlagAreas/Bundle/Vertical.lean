module

public import FlagAreas.Bundle.Pullback

/-! The vertical directions are exactly the kernel of the chart differential. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Bundle

variable {n : ℕ} {r : Fin n}
variable {A B D : Mat n} {U : Frame n}

open Complex

def axes (a : Fin n → ℝ) : Mat n := Matrix.diagonal (fun j => (a j : ℂ) * I)

theorem axes_skew (a : Fin n → ℝ) : Skew (axes a) := by
  ext i j
  by_cases h : i = j
  · subst j; simp [axes]
  simp [axes,h,Ne.symm h]

theorem axes_eta (U : Frame n) (a : Fin n → ℝ) :
    eta U ((U : Mat n) * axes a) = a := by
  funext j
  simp [body,axes]

theorem axes_metric (a b : Fin n → ℝ) :
    metric (axes a) (axes b) = (∑ j, a j * b j) / 2 := by
  simp [metric,axes,diagonal_mul_diagonal,trace,diag_apply,Complex.re_sum]

theorem angle_metric (i j : Fin n) : metric (angle i) (angle j) =
    if i = j then 1 / 2 else 0 := by
  have H (k : Fin n) : angle k = axes (Pi.single k 1) := by
    ext a b
    by_cases h : a = b
    · subst b
      by_cases e : a = k
      · subst k; simp [angle,axes]
      simp [angle,axes,e,Ne.symm e]
    simp [angle,axes,h,single_apply]
    grind
  rw [H,H,axes_metric]
  simp [Pi.single_apply,Finset.sum_ite_eq,eq_comm]
  split <;> simp_all

theorem vertical (h : InChart U r) (ha : Skew A) :
    differential U r ((U : Mat n) * A) = 0 ↔ ∃ a : Fin n → ℝ, A = axes a := by
  constructor
  · intro e
    let d (j : Fin n) := ((U : Mat n) * A) r j / U r j
    have H : (U : Mat n) * A = (U : Mat n) * Matrix.diagonal d := by
      ext i j
      have he := congrArg (fun M : Mat n => M i j) e
      simp only [differential,Matrix.of_apply,Matrix.zero_apply,div_eq_zero_iff,
        h j,or_false,sub_eq_zero] at he
      rw [mul_diagonal,he]
      simp only [d,chart,Matrix.of_apply]
      ring
    have hv : (U : Mat n)ᴴ * (U : Mat n) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
    have he := congrArg (fun M => (U : Mat n)ᴴ * M) H
    simp only [← mul_assoc,hv,one_mul] at he
    refine ⟨fun j => (A j j).im,?_⟩
    have K (j : Fin n) : d j = ((A j j).im : ℂ) * I := by
      have hr := congrArg Complex.re (ha.entry j j)
      simp at hr
      have E : d j = A j j := by rw [he,diagonal_apply_eq]
      rw [E]
      apply Complex.ext <;> simp
      linarith
    exact he.trans (congrArg Matrix.diagonal (funext K))
  rintro ⟨a,rfl⟩
  ext i j
  simp only [differential,Matrix.of_apply,chart,axes,mul_diagonal,Matrix.zero_apply]
  have hv := h j
  field_simp
  ring

end FlagAreas.Bundle
