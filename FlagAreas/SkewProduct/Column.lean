module

public import FlagAreas.SkewProduct.Circle
public import FlagAreas.Area.Vertical
public import FlagAreas.Symmetry.Haar

/-! Rotating one column, and the corresponding second derivative. -/

open FlagAreas.Berger FlagAreas.Construction
open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.SkewProduct

variable {n : ℕ}


variable {F : Mat n → ℂ}

def scalar (V : Frame 1) : Circle :=
  ⟨V 0 0,mem_sphere_zero_iff_norm.mpr (by
    have H := weights_sum V 0
    simp [weights] at H
    rcases H with H|H <;> linarith [norm_nonneg (V 0 0)])⟩

def phasesAt (i : Fin n) (V : Frame 1) : Torus n := fun j =>
  if i = j then scalar V else 1

def turn (i : Fin n) (U : Frame n) (V : Frame 1) : Frame n := U * phaseMatrix (phasesAt i V)

def insert (i : Fin n) (M : Mat n) (N : Mat 1) : Mat n :=
  M * Matrix.diagonal (fun j => if i = j then N 0 0 else 1)

theorem turn_entry (i : Fin n) (U : Frame n) (V : Frame 1) (r j : Fin n) :
    turn i U V r j = U r j * (if i = j then V 0 0 else 1) := by
  rw [turn,rotate_entry]
  by_cases h : i = j <;> simp [phasesAt,h,scalar]

theorem turn_coe (i : Fin n) (U : Frame n) (V : Frame 1) :
    (turn i U V : Mat n) = insert i U V := by
  ext r j
  rw [turn_entry,insert,Matrix.mul_diagonal]

theorem turn_one (i : Fin n) (U : Frame n) : turn i U 1 = U := by
  apply Matrix.UnitaryGroup.ext
  intro r j
  simp [turn_entry]

theorem turn_cont (i : Fin n) :
    Continuous (fun z : Frame n × Frame 1 => turn i z.1 z.2) := by
  have hc : Continuous scalar := by
    unfold scalar
    apply Continuous.subtype_mk
    exact (Matrix.entryLinearMap ℝ ℂ (0 : Fin 1) (0 : Fin 1)).toContinuousLinearMap.continuous.comp continuous_subtypeVal
  have hp : Continuous (phasesAt i) := by
    apply continuous_pi
    intro j
    by_cases h : i = j
    · simpa [phasesAt,h] using hc
    · simpa [phasesAt,h] using (continuous_const (X := Frame 1) (y := (1 : Circle)))
  exact continuous_fst.mul (Symmetry.phase_continuous.comp (hp.comp continuous_snd))

theorem insert_smooth (i : Fin n) (M : Mat n) :
    ContDiff ℝ 2 (insert i M) := by
  have h : ContDiff ℝ 2 (fun N : Mat 1 => N 0 0) :=
    (Matrix.entryLinearMap ℝ ℂ (0 : Fin 1) (0 : Fin 1)).toContinuousLinearMap.contDiff
  have he : insert i M = fun N => M * (1 + (N 0 0 - 1) • (single i i 1 : Mat n)) := by
    funext N
    unfold insert
    congr 1
    ext j k
    by_cases hj : i = j
    · subst j
      by_cases hk : i = k
      · subst k; simp
      · simp [hk]
    · by_cases hk : j = k
      · subst k; simp [hj]
      · simp [hk,hj]
  rw [he]
  exact contDiff_const.mul (contDiff_const.add ((h.sub contDiff_const).smul contDiff_const))

def verticalPart (i : Fin n) (F : Mat n → ℂ) (U : Frame n) :=
  deriv (deriv (fun s => F (flow U (vertical i) s))) 0 / 2

theorem turn_flow (i : Fin n) (U : Frame n) (V : Frame 1) (s : ℝ) :
    insert i U (flow V (direction 0 0) s) = flow (turn i U V) (vertical i) s := by
  ext r j
  rw [insert,Matrix.mul_diagonal,Area.vertical_entry,turn_entry,
    show direction (0 : Fin 1) 0 = vertical 0 by simp [direction],Area.vertical_entry]
  by_cases h : i = j <;> simp [Area.speed,h,mul_assoc]

theorem turn_op (i : Fin n) (U : Frame n) (V : Frame 1) :
    matrixOperator direction (F ∘ insert i U) V = verticalPart i F (turn i U V) := by
  simp only [matrixOperator,Fin.sum_univ_one,Function.comp_apply,turn_flow,verticalPart]

open Uniqueness Symmetry

def partialDir (S : Finset (Fin n)) (i j : Fin n) : Mat n :=
  if i ∈ S then direction i j else horizontalDir i j

@[simp] theorem partial_empty : partialDir (∅ : Finset (Fin n)) = horizontalDir := by
  funext i j; simp [partialDir]

@[simp] theorem partial_full : partialDir (Finset.univ : Finset (Fin n)) = direction := by
  funext i j; simp [partialDir]

theorem partial_step (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) (U : Frame n) :
    matrixOperator (partialDir (Insert.insert i S)) F U =
      matrixOperator (partialDir S) F U + verticalPart i F U := by
  let G (H : Mat n) := deriv (deriv (fun s => F (flow U H s))) 0
  have E (j k : Fin n) :
      G (partialDir (Insert.insert i S) j k) =
        G (partialDir S j k) + if i = j then (if i = k then G (vertical i) else 0) else 0 := by
    by_cases hj : i = j
    · subst j
      by_cases hk : i = k
      · subst k
        have h0 : G 0 = 0 := by simp [G,flow]
        simp [partialDir,horizontalDir,hi,h0,direction,vertical]
      · simp [partialDir,hi,horizontalDir,hk]
    · simp [partialDir,Ne.symm hj,hj]
  change (∑ j, ∑ k, G (partialDir (Insert.insert i S) j k)) / 2 =
    (∑ j, ∑ k, G (partialDir S j k)) / 2 + G (vertical i) / 2
  simp_rw [E,Finset.sum_add_distrib]
  rw [add_div]
  simp

theorem vertical_translate (hf : ContDiff ℝ 2 F) (z : Torus n) (U : Frame n) (i : Fin n) :
    verticalPart i (translate F (phaseMatrix z)) U = verticalPart i F (U * phaseMatrix z) := by
  have E (G : Mat n → ℂ) (hG : ContDiff ℝ 2 G) (X : Frame n) :
      verticalPart i G X = along (vertical i) (along (vertical i) G) X / 2 := by
    have hd := hG.differentiable (by norm_num)
    rw [verticalPart,show deriv (fun s => G (flow X (vertical i) s)) =
      (fun t => along (vertical i) G (flow X (vertical i) t)) from
      funext fun t => deriv_flow_test X (vertical i) t hd,
      deriv_flow_test X (vertical i) 0 ((along_contDiff hG _).differentiable (by norm_num)), flow_zero]
  have e : Symmetry.rotate (phaseMatrix z) (vertical i) = vertical i := by
    simpa [direction] using rotate_vertical z i
  rw [E _ (translate_smooth hf _), E _ hf,
    along_translate (hf.differentiable (by norm_num)),e,
    along_translate ((along_contDiff hf _).differentiable (by norm_num)),e]
  rfl

theorem partial_translate (hf : ContDiff ℝ 2 F) (z : Torus n) (U : Frame n) (S : Finset (Fin n)) :
    matrixOperator (partialDir S) (translate F (phaseMatrix z)) U =
      matrixOperator (partialDir S) F (U * phaseMatrix z) := by
  induction S using Finset.induction_on with
  | empty => simpa using horizontal_translate hf U z
  | @insert i S hi ih => rw [partial_step S i hi,partial_step S i hi,ih,vertical_translate hf]

theorem vertical_cont (hf : ContDiff ℝ 2 F) (i : Fin n) : Continuous (verticalPart i F) := by
  have H := (matrixOperator_continuous (partialDir ({i} : Finset (Fin n))) hf).sub
    (matrixOperator_continuous (partialDir ∅) hf)
  have he (U : Frame n) := partial_step (F := F) ∅ i (by simp) U
  convert H using 1
  funext U
  change _ = matrixOperator (partialDir (Insert.insert i ∅)) F U - _
  rw [he,add_sub_cancel_left]

end FlagAreas.SkewProduct
