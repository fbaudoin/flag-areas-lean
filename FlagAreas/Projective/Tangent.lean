module

public import FlagAreas.Projective.Metric

/-! The linearized orthogonality relations describe exactly the horizontal chart velocities. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Projective

variable {n : ℕ} {r : Fin n} {U : Frame n} {A D : Mat n}

open FlagAreas.Bundle (differential)

/-- The pivot is fixed and distinct columns remain orthogonal to first order. -/
def Tangent (r : Fin n) (Z V : Mat n) :=
  (∀ j, V r j = 0) ∧ ∀ i j, i ≠ j → (Zᴴ * V + Vᴴ * Z) i j = 0

def body (U : Frame n) (r : Fin n) (V : Mat n) :=
  (U : Mat n)ᴴ * (V * Matrix.diagonal (U r))

def lift (U : Frame n) (r : Fin n) (V : Mat n) :=
  body U r V - Matrix.diagonal (body U r V).diag

theorem body_eq (h : InChart U r) (V : Mat n) (i j : Fin n) :
    body U r V i j = conj (U r i) * ((chart U r)ᴴ * V) i j * U r j := by
  have E : (U : Mat n) = chart U r * Matrix.diagonal (U r) := by
    ext k l
    rw [mul_diagonal]
    exact (div_mul_cancel₀ _ (h l)).symm
  unfold body
  rw [← mul_assoc,mul_diagonal]
  conv_lhs => lhs; rw [E]
  rw [conjTranspose_mul,mul_assoc,diagonal_conjTranspose,diagonal_mul]
  rfl

theorem relation (h : InChart U r) (V : Mat n) (i j : Fin n) :
    (body U r V + (body U r V)ᴴ) i j =
      conj (U r i) * ((chart U r)ᴴ * V + Vᴴ * chart U r) i j * U r j := by
  have E : (Vᴴ * chart U r) i j = conj (((chart U r)ᴴ * V) j i) := by
    rw [← show ((chart U r)ᴴ * V)ᴴ = Vᴴ * chart U r by simp]
    rfl
  simp only [Matrix.add_apply,conjTranspose_apply,Complex.star_def,body_eq h,map_mul,
    starRingEnd_self_apply,E]
  ring

theorem skew_iff (h : InChart U r) (V : Mat n) :
    Skew (lift U r V) ↔ ∀ i j, i ≠ j →
      ((chart U r)ᴴ * V + Vᴴ * chart U r) i j = 0 := by
  have K (i j : Fin n) (hne : i ≠ j) :
      (lift U r V + (lift U r V)ᴴ) i j = 0 ↔
      ((chart U r)ᴴ * V + Vᴴ * chart U r) i j = 0 := by
    rw [show (lift U r V + (lift U r V)ᴴ) i j = (body U r V + (body U r V)ᴴ) i j by
      simp [lift,hne],relation h]
    simp [h i,h j]
  constructor
  · intro ha i j hij
    apply (K i j hij).mp
    rw [ha,add_neg_cancel,Matrix.zero_apply]
  intro hv
  have E : lift U r V + (lift U r V)ᴴ = 0 := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [lift]
    exact (K i j hij).mpr (hv i j hij)
  exact eq_neg_of_add_eq_zero_right E

theorem horizontal (U : Frame n) (r : Fin n) (V : Mat n) : Horizontal (lift U r V) := by
  intro j
  simp [lift]


theorem right_inverse (h : InChart U r) {V : Mat n} (hv : ∀ j, V r j = 0) :
    differential U r (↑U * lift U r V) = V := by
  have E : (U : Mat n) * body U r V = V * Matrix.diagonal (U r) := by
    have H : (U : Mat n) * (U : Mat n)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
    rw [body,← mul_assoc,H,one_mul]
  ext i j
  simp only [lift,mul_sub,E,differential,chart,Matrix.of_apply,Matrix.sub_apply,
    mul_diagonal,hv,zero_mul,zero_sub]
  have := h j
  field_simp
  ring

theorem left_inverse (h : InChart U r) (hh : Horizontal A) :
    lift U r (differential U r (↑U * A)) = A := by
  let d := fun j => ((U : Mat n) * A) r j / U r j
  have E : differential U r (↑U * A) * Matrix.diagonal (U r) =
      (U : Mat n) * A - (U : Mat n) * Matrix.diagonal d := by
    ext i j
    simp only [mul_diagonal,differential,chart,Matrix.of_apply,Matrix.sub_apply,d]
    rw [div_mul_cancel₀ _ (h j)]
    ring
  have K : body U r (differential U r (↑U * A)) = A - Matrix.diagonal d := by
    have H : (U : Mat n)ᴴ * (U : Mat n) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
    rw [body,E,← mul_sub,← mul_assoc,H,one_mul]
  unfold Horizontal at hh
  ext i j
  by_cases hij : i = j
  · subst j; simp [lift,hh]
  simp [lift,K,hij]

theorem tangent_iff (h : InChart U r) (V : Mat n) :
    Tangent r (chart U r) V ↔ ∃! A : Mat n, Skew A ∧ Horizontal A ∧
      differential U r (↑U * A) = V := by
  constructor
  · intro hv
    refine ⟨lift U r V,⟨(skew_iff h V).mpr hv.2,horizontal _ _ _,right_inverse h hv.1⟩,?_⟩
    rintro A ⟨_,hh,rfl⟩
    exact (left_inverse h hh).symm
  rintro ⟨A,⟨ha,hh,rfl⟩,_⟩
  refine ⟨fun j => ?_,(skew_iff h _).mp ?_⟩
  · simp [differential,pivot U r h]
  rwa [left_inverse h hh]


theorem positive (h : InChart U r) {V : Mat n} (hv : Tangent r (chart U r) V)
    (hne : V ≠ 0) : 0 < product r (chart U r) V := by
  obtain ⟨A,⟨ha,hh,rfl⟩,_⟩ := (tangent_iff h _).mp hv
  have hn : A ≠ 0 := by
    intro e
    apply hne
    ext i j
    simp [e,differential]
  obtain ⟨i,j,hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext h)
  rw [← isometry h ha hh,metric_sum_sq A ha]
  refine div_pos (Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ⟨i,Finset.mem_univ _,?_⟩) (by norm_num)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j,Finset.mem_univ _,
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hij)⟩

theorem realize (h : InChart U r) {V : Mat n} (hv : Tangent r (chart U r) V) :
    ∃ F : ℝ → Frame n, F 0 = U ∧ (∀ᶠ s in 𝓝 (0:ℝ), InChart (F s) r) ∧
      ∀ i j, HasDerivAt (fun s => chart (F s) r i j) (V i j) 0 := by
  obtain ⟨A,⟨ha,hh,rfl⟩,_⟩ := (tangent_iff h _).mp hv
  let F := fun s => (⟨flow U A s,flow_unitary U ha s⟩ : Frame n)
  have he : F 0 = U := Subtype.ext (flow_zero U A)
  have hd : HasDerivAt (fun s => (F s : Mat n)) ((U : Mat n) * A) 0 := by
    have H := flow_deriv U A 0
    rw [flow_zero] at H
    exact H
  refine ⟨F,he,?_,?_⟩
  · unfold InChart
    apply eventually_all.mpr
    intro j
    have H : F 0 r j ≠ 0 := by rw [he]; exact h j
    exact (entry_deriv hd r j).continuousAt.eventually_ne H
  intro i j
  have hc : InChart (F 0) r := he.symm ▸ h
  have H := Bundle.chart_deriv hc hd i j
  rw [he] at H
  exact H


theorem of_curve {Z : ℝ → Mat n} {V : Mat n}
    (h : ∀ᶠ s in 𝓝 (0:ℝ), AffineImage r (Z s))
    (hd : ∀ i j, HasDerivAt (fun s => Z s i j) (V i j) 0) :
    Tangent r (Z 0) V := by
  constructor
  · intro j
    have H : HasDerivAt (fun s => Z s r j) 0 0 :=
      (hasDerivAt_const _ (1:ℂ)).congr_of_eventuallyEq (h.mono fun _ hx => hx.pivot j)
    exact (hd r j).unique H
  intro i j hij
  let f := fun s => ∑ k, conj (Z s k i) * Z s k j
  have E : f =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
    filter_upwards [h] with s hs
    unfold f
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r),hs.pair _ _ hij,hs.pivot,hs.pivot]
    simp
  have H : HasDerivAt f (∑ k, (conj (V k i) * Z 0 k j + conj (Z 0 k i) * V k j)) 0 := by
    apply HasDerivAt.fun_sum
    intro k _
    exact (deriv_conj (hd k i)).mul (hd k j)
  have K := H.unique ((hasDerivAt_const _ (0:ℂ)).congr_of_eventuallyEq E)
  simpa only [Matrix.add_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    Finset.sum_add_distrib,add_comm] using K

theorem velocities (h : InChart U r) (V : Mat n) :
    Tangent r (chart U r) V ↔ ∃ Z : ℝ → Mat n, Z 0 = chart U r ∧
      (∀ᶠ s in 𝓝 (0:ℝ), AffineImage r (Z s)) ∧
      ∀ i j, HasDerivAt (fun s => Z s i j) (V i j) 0 := by
  constructor
  · intro hv
    obtain ⟨F,e,c,d⟩ := realize h hv
    exact ⟨fun s => chart (F s) r,congrArg (fun M => chart M r) e,
      c.mono fun _ h => chart_image _ h,d⟩
  rintro ⟨Z,hz,hc,hd⟩
  rw [← hz]
  exact of_curve hc hd

end FlagAreas.Projective
