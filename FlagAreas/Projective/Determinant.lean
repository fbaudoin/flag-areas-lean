module

public import FlagAreas.Projective.Kahler
public import FlagAreas.Unitary.Geodesic

/-! Jacobi's determinant differential and the trace of the connection. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Projective

variable {n : ℕ} {r : Fin n} {U : Frame n} {A B D V W : Mat n}
open FlagAreas.Bundle (differential base)


variable {F : ℝ → Mat n} {t : ℝ}

theorem minor_vanish {σ : Equiv.Perm (Fin n)} (hs : σ ≠ 1) (i : Fin n) :
    ∏ j ∈ Finset.univ.erase i, (1 : Mat n) (σ j) j = 0 := by
  by_contra hn
  have H (j : Fin n) (hj : j ≠ i) : σ j = j := by
    by_contra h
    apply hn
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩) (one_apply_ne h)
  apply hs
  apply Equiv.ext; intro j
  change σ j = j
  by_cases hj : j = i
  · subst j
    by_contra he
    exact he (σ.injective (H (σ i) he))
  exact H j hj

theorem det_at_one (hf : F t = 1) (hd : HasDerivAt F D t) :
    HasDerivAt (fun s => (F s).det) D.trace t := by
  let L (σ : Equiv.Perm (Fin n)) :=
    (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * ∑ i, (∏ j ∈ Finset.univ.erase i, F t (σ j) j) * D (σ i) i
  have he : ∑ σ, L σ = D.trace := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp [L,hf,Matrix.trace,Matrix.one_apply]
    · intro σ _ hs
      simp only [L,hf,minor_vanish hs,zero_mul,Finset.sum_const_zero,mul_zero]
    simp
  rw [← he]
  simp_rw [Matrix.det_apply']
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_finsetProd (f := fun i s => F s (σ i) i) (f' := fun i => D (σ i) i)
  intro i _
  exact (Matrix.entryLinearMap ℝ ℂ (σ i) i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd

theorem det_deriv (hf : F t = (U : Mat n)) (hd : HasDerivAt F D t) :
    HasDerivAt (fun s => (F s).det) ((U : Mat n).det * ((U : Mat n)ᴴ * D).trace) t := by
  have h : (U : Mat n)ᴴ * F t = 1 := by rw [hf];exact Matrix.mem_unitaryGroup_iff'.mp U.property
  have H := (det_at_one (F := fun s => (U : Mat n)ᴴ * F s) h
    (hd.const_mul (U : Mat n)ᴴ)).const_mul (U : Mat n).det
  have E : (U : Mat n) * (U : Mat n)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  simpa only [← Matrix.det_mul,← mul_assoc,E,one_mul] using H

theorem trace_phase (ha : Skew A) : -Complex.I * A.trace = ↑(A.trace.im) := by
  have H := congrArg Complex.re (trace_conjTranspose A)
  rw [show Aᴴ = -A from ha,trace_neg] at H
  simp at H
  apply Complex.ext <;> simp
  linarith

theorem log_det (hf : F t = (U : Mat n)) (hd : HasDerivAt F D t)
    (hs : Skew ((U : Mat n)ᴴ * D)) :
    -Complex.I * deriv (fun s => (F s).det) t / (U : Mat n).det =
      ↑(∑ j, Bundle.eta U D j) := by
  have hn := det_ne_zero_of_left_inverse (show (U : Mat n)ᴴ * (U : Mat n) = 1 from
    Matrix.mem_unitaryGroup_iff'.mp U.property)
  rw [(det_deriv hf hd).deriv,← mul_assoc,mul_right_comm,mul_div_cancel_right₀ _ hn,trace_phase hs]
  simp only [Matrix.trace,Complex.im_sum]
  rfl

variable {γ : ℝ → Frame n}

theorem sum_base (h : InChart (γ t) r)
    (hd : HasDerivAt (fun s => (γ s : Mat n)) D t)
    (hp : ∀ᶠ s in 𝓝 t, ∀ j, (γ s r j).im = 0) :
    (↑(∑ j, base r (chart (γ t) r) (differential (γ t) r D) j) : ℂ) =
      -Complex.I * deriv (fun s => (γ s : Mat n).det) t / (γ t : Mat n).det := by
  have H := FlagAreas.Unitary.rate_skew (γ := γ) (t := t) hd.differentiableAt
  have he : deriv (FlagAreas.Unitary.matrix ∘ γ) t = D := hd.deriv
  unfold FlagAreas.Unitary.rate at H
  erw [he] at H
  rw [log_det (F := fun s => (γ s : Mat n)) rfl hd H]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hD : HasDerivAt (fun s => (γ s r j).im) (D r j).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (entry_deriv hd r j)
  have hz : (D r j).im = 0 := hD.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    (hp.mono fun _ hw => hw j))
  rw [Bundle.decomposition h]
  simp [Complex.div_im,hz,hp.self_of_nhds j]
theorem section_diff (h : AffineImage r (F t)) (hd : HasDerivAt F D t) :
    DifferentiableAt ℝ (fun s => normalized (F s)) t := by
  let a (s : ℝ) (j : Fin n) := (colLength (F s) j : ℂ)⁻¹
  have ha : DifferentiableAt ℝ a t := by
    refine differentiableAt_pi.mpr fun j => ?_
    have H : DifferentiableAt ℝ (fun s => colLength (F s) j) t := by
      apply DifferentiableAt.sqrt
      · exact DifferentiableAt.fun_sum fun i _ => (entry_deriv hd i j).differentiableAt.norm_sq ℂ
      exact (Real.sqrt_pos.mp (h.length_pos j)).ne'
    exact (Complex.ofRealCLM.differentiableAt.comp t H).inv
      (Complex.ofReal_ne_zero.mpr (h.length_pos j).ne')
  have e : (fun s => normalized (F s)) = fun s => F s * Matrix.diagonal (a s) := by
    funext s
    ext i j
    rw [mul_diagonal]
    exact div_eq_mul_inv _ _
  rw [e]
  exact hd.differentiableAt.mul
    ((Matrix.diagonalLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap.differentiableAt.comp t ha)

theorem section_trace (h : ∀ s, AffineImage r (F s)) (hd : HasDerivAt F D t) :
    (↑(∑ j, base r (F t) D j) : ℂ) =
      -Complex.I * deriv (fun s => (normalized (F s)).det) t / (normalized (F t)).det := by
  let G (s : ℝ) := (h s).frame
  have H : HasDerivAt (fun s => (G s : Mat n)) (deriv (fun s => normalized (F s)) t) t :=
    (section_diff (h t) hd).hasDerivAt
  have hp : ∀ᶠ s in 𝓝 t, ∀ j, (G s r j).im = 0 := by
    filter_upwards with s j
    rw [show G s r j = _ from (h s).frame_pivot j,← Complex.ofReal_one,← Complex.ofReal_div]
    simp
  have E : differential (G t) r (deriv (fun s => normalized (F s)) t) = D := by
    ext i j
    have H' := Bundle.chart_deriv (F := G) (h t).frame_inChart H i j
    simp only [G,AffineImage.chart_frame] at H'
    exact H'.unique (entry_deriv hd i j)
  have K := sum_base (γ := G) (h t).frame_inChart H hp
  rw [E,show chart (G t) r = _ from (h t).chart_frame] at K
  exact K
end FlagAreas.Projective
