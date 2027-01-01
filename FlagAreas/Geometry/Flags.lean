module

public import FlagAreas.Geometry.Torus

/-! Full flags as nested subspaces and as unitary frames modulo column phases. -/

open Matrix Module Submodule Set Complex
open scoped InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Geometry

abbrev Ambient (n : ℕ) := EuclideanSpace ℂ (Fin n)

variable {n : ℕ}

def column (U : Frame n) (j : Fin n) : Ambient n :=
  WithLp.toLp 2 (fun i => U i j)

theorem columns_orthonormal (U : Frame n) : Orthonormal ℂ (column U) := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [PiLp.inner_apply, ← column_pair U j k]
  apply Finset.sum_congr rfl
  intro i _
  simp [column, RCLike.inner_apply, mul_comm]

/-- Include the zero and total subspaces. Dimensions force strict inclusions. -/
structure FullFlag (n : ℕ) where
  space : Fin (n+1) → Submodule ℂ (Ambient n)
  mono : Monotone space
  dim : ∀ i, finrank ℂ (space i) = i.val

theorem FullFlag.strict (W : FullFlag n) : StrictMono W.space := by
  intro i j h
  refine lt_of_le_of_ne (W.mono h.le) fun e => ?_
  have E := W.dim i
  rw [e, W.dim j] at E
  exact h.ne (Fin.ext E.symm)

def columnSpan (U : Frame n) (i : Fin (n+1)) :=
  Submodule.span ℂ (column U '' {j | j.val < i.val})

theorem columnSpan_rank (U : Frame n) (i : Fin (n+1)) :
    finrank ℂ (columnSpan U i) = i.val := by
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have H := (columns_orthonormal U).linearIndependent.comp (Fin.castLE hi)
    (Fin.castLE_injective hi)
  have he : range (column U ∘ Fin.castLE hi) = column U '' {j | j.val < i.val} := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨_, j.isLt, rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j.val, hj⟩, rfl⟩
  have hr := finrank_span_eq_card H
  rwa [he, Fintype.card_fin] at hr

def flag (U : Frame n) : FullFlag n where
  space := columnSpan U
  mono := fun _ _ h => span_mono (image_mono fun _ h' => Nat.lt_of_lt_of_le h' h)
  dim := columnSpan_rank U

def FullFlag.line (W : FullFlag n) (j : Fin n) :=
  (W.space j.castSucc)ᗮ ⊓ W.space j.succ

theorem FullFlag.line_dim (W : FullFlag n) (j : Fin n) :
    finrank ℂ (W.line j) = 1 := by
  apply finrank_add_inf_finrank_orthogonal' (W.mono (Fin.castSucc_le_succ j))
  rw [W.dim, W.dim]
  rfl

theorem column_mem_line (U : Frame n) (j : Fin n) : column U j ∈ (flag U).line j := by
  constructor
  · have h : columnSpan U j.castSucc ≤ (ℂ ∙ column U j)ᗮ := by
      apply span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      apply mem_orthogonal_singleton_iff_inner_right.mpr
      rw [orthonormal_iff_ite.mp (columns_orthonormal U), ite_eq_right]
      exact (show i < j from hi).ne.symm
    exact orthogonal_le h ((ℂ ∙ column U j).le_orthogonal_orthogonal
      (mem_span_singleton_self _))
  · change column U j ∈ columnSpan U j.succ
    exact subset_span ⟨j, by simp, rfl⟩

theorem FullFlag.ext {W V : FullFlag n} (h : ∀ i, W.space i = V.space i) : W = V := by
  cases W
  cases V
  congr
  exact funext h

theorem flag_eq_of_lines (U : Frame n) (W : FullFlag n)
    (h : ∀ j, column U j ∈ W.line j) : flag U = W := by
  apply FullFlag.ext
  intro i
  refine eq_of_le_of_finrank_eq ?_ (((flag U).dim i).trans (W.dim i).symm)
  change columnSpan U i ≤ _
  apply span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  exact W.mono (show j.succ ≤ i from hj) (h j).2

theorem flag_eq_iff (U V : Frame n) : flag U = flag V ↔ SamePhases U V := by
  constructor
  · intro h
    have H (j : Fin n) : ∃ c : ℂ, ‖c‖ = 1 ∧ c • column U j = column V j := by
      let S := (flag U).line j
      have hV : column V j ∈ S := by unfold S; rw [h]; exact column_mem_line _ _
      let v : S := ⟨column U j, column_mem_line U j⟩
      have hv : v ≠ 0 := by
        intro e
        exact (columns_orthonormal U).ne_zero j (congrArg Subtype.val e)
      obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' (K := ℂ) v hv).mp
        ((flag U).line_dim j) ⟨column V j, hV⟩
      have he : c • column U j = column V j := congrArg Subtype.val hc
      refine ⟨c, ?_, he⟩
      have hnorm := congrArg norm he
      rwa [norm_smul, (columns_orthonormal U).1, (columns_orthonormal V).1, mul_one] at hnorm
    choose d hn hd using H
    refine ⟨d, hn, fun i j => ?_⟩
    have e := congrArg (fun v : Ambient n => v i) (hd j)
    simpa [column, mul_comm] using e.symm
  · rintro ⟨d, _, hd⟩
    symm
    apply flag_eq_of_lines
    intro j
    have he : column V j = d j • column U j := by
      ext i
      simp [column, hd, mul_comm]
    rw [he]
    exact Submodule.smul_mem _ _ (column_mem_line U j)

theorem FullFlag.unit_vector (W : FullFlag n) (j : Fin n) :
    ∃ v : Ambient n, v ∈ W.line j ∧ ‖v‖ = 1 := by
  have : Nontrivial (W.line j) := (finrank_pos_iff (R := ℂ)).mp (by rw [W.line_dim]; decide)
  obtain ⟨v,hv⟩ := exists_ne (0 : W.line j)
  refine ⟨↑((‖v‖⁻¹ : ℝ) • v), Subtype.property _, ?_⟩
  change ‖(‖v‖⁻¹ : ℝ) • v‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem flag_surjective : Function.Surjective (flag (n := n)) := by
  intro W
  choose v hv hn using W.unit_vector
  have ho {i j : Fin n} (h : i < j) : inner ℂ (v i) (v j) = 0 :=
    (mem_orthogonal _ _).mp (hv j).1 _
      (W.mono (show i.succ ≤ j.castSucc from h) (hv i).2)
  have onv : Orthonormal ℂ v := by
    refine ⟨hn, fun i j h => ?_⟩
    rcases lt_or_gt_of_ne h with h | h
    · exact ho h
    · rw [← inner_conj_symm, ho h, map_zero]
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => v j i
  have hu : M ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    apply Matrix.ext
    intro j k
    rw [Matrix.one_apply, ← orthonormal_iff_ite.mp onv j k]
    simp [Matrix.mul_apply, Matrix.star_apply, M, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  exact ⟨⟨M,hu⟩, flag_eq_of_lines _ W (fun j => hv j)⟩

/-- Equivalence relation for the right diagonal torus action. -/
def phaseRelation (n : ℕ) : Setoid (Frame n) where
  r := SamePhases
  iseqv := ⟨fun U => (flag_eq_iff U U).mp rfl,
    fun {U V} h => (flag_eq_iff V U).mp ((flag_eq_iff U V).mpr h).symm,
    fun {U V W} h k => (flag_eq_iff U W).mp
      (((flag_eq_iff U V).mpr h).trans ((flag_eq_iff V W).mpr k))⟩

/-- Identification of the set of full flags with the quotient of U(n)
by right multiplication by diagonal phases. -/
def quotientEquiv (n : ℕ) : Quotient (phaseRelation n) ≃ FullFlag n :=
  let f := Quotient.lift (s := phaseRelation n) flag (fun U V h => (flag_eq_iff U V).mpr h)
  Equiv.ofBijective f (by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with
      | _ U =>
        induction y using Quotient.inductionOn with
        | _ V => exact fun h => Quotient.sound ((flag_eq_iff U V).mp h)
    · intro W
      obtain ⟨U, rfl⟩ := flag_surjective W
      exact ⟨Quotient.mk _ U, rfl⟩)

/-- The squared row moduli descend to functions on full flags. -/
def FullFlag.weights (W : FullFlag n) (r : Fin n) : Fin n → ℝ :=
  Quotient.lift (fun U => Geometry.weights U r)
    (fun _ _ h => (SamePhases.weights_eq h r).symm) ((quotientEquiv n).symm W)

theorem flag_weights (U : Frame n) (r : Fin n) :
    (flag U).weights r = weights U r := by
  change ((quotientEquiv n) (Quotient.mk _ U)).weights r = _
  rw [FullFlag.weights, Equiv.symm_apply_apply]
  rfl

theorem flag_chart_eq {U V : Frame n} {r : Fin n} (hu : InChart U r) (hv : InChart V r) :
    chart U r = chart V r ↔ flag U = flag V := by
  rw [chart_eq_iff hu hv, flag_eq_iff]

end FlagAreas.Geometry
