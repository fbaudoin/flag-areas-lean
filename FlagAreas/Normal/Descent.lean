module

public import FlagAreas.Normal.Green
public import FlagAreas.Area.Vertical

/-! Descent of the horizontal trace and the gradient pairing to nested flags. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

open FlagAreas.Affine Symmetry Uniqueness

theorem vertical_constant (hi : invariant F) (V : Frame n) (i : Fin n) :
    (fun s => F (flow V (vertical i) s)) = fun _ => F V := by
  funext s
  have hh : Skew (vertical i) := by simpa [direction] using direction_skew i i
  let W : Frame n := ⟨_,flow_unitary V hh s⟩
  have h : SamePhases V W :=
    ⟨fun j => Complex.exp (↑(s * Area.speed i j) * Complex.I),
      fun j => Complex.norm_exp_ofReal_mul_I _, fun r j => Area.vertical_entry V i r j s⟩
  exact hi W V ((flag_eq_iff _ _).mpr h).symm

theorem lap_full (hi : invariant F) (V : Frame n) :
    lap direction F V = lap horizontalDir F V := by
  rw [lap,lap,Area.operator_split]
  simp [vertical_constant hi]

theorem along_eq (h : ContDiff ℝ 2 F) (_hh : Skew H) (U : Frame n) :
    along H F U = deriv (fun s => F (flow U H s)) 0 := by
  rw [deriv_flow_test _ _ _ (h.differentiable (by norm_num)),flow_zero]

theorem along_congr (h : ContDiff ℝ 2 F) (k : ContDiff ℝ 2 G)
    (he : ∀ U : Frame n, F U = G U) (hh : Skew H) (U : Frame n) :
    along H F U = along H G U := by
  rw [along_eq h hh,along_eq k hh]
  exact congrArg (fun f : ℝ → ℂ => deriv f 0)
    (funext fun s => he ⟨_,flow_unitary U hh s⟩)

theorem lap_congr (he : ∀ U : Frame n, F U = G U) (U : Frame n) :
    lap horizontalDir F U = lap horizontalDir G U := by
  have E (i j : Fin n) : (fun s => F (flow U (horizontalDir i j) s)) =
      (fun s => G (flow U (horizontalDir i j) s)) :=
    funext fun s => he ⟨_,flow_unitary U (horizontalDir_skew i j) s⟩
  simp only [lap,matrixOperator,E]

theorem lap_flag (h : ContDiff ℝ 2 F) (hi : invariant F) {U V : Frame n}
    (he : flag U = flag V) : lap horizontalDir F U = lap horizontalDir F V := by
  obtain ⟨z,rfl⟩ := (samePhases_iff U V).mp ((flag_eq_iff _ _).mp he)
  rw [lap,lap,← horizontal_translate h U z]
  exact lap_congr (G := translate F (phaseMatrix z)) (fun W => hi W _ (flag_phase W z).symm) U

def tensor (F G : Mat n → ℂ) (V : Frame n) : Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun A B => along A F V * along B G V)
    (by intros; simp [along,Matrix.mul_add,add_mul])
    (by intros; simp [along]; ring)
    (by intros; simp [along,mul_add])
    (by intros; simp [along]; ring)

theorem pairing_congr {F' G' : Mat n → ℂ}
    (h : ContDiff ℝ 2 F) (k : ContDiff ℝ 2 G) (h' : ContDiff ℝ 2 F') (k' : ContDiff ℝ 2 G')
    (hf : ∀ U : Frame n, F U = F' U) (hg : ∀ U : Frame n, G U = G' U) (U : Frame n) :
    pairing horizontalDir F G U = pairing horizontalDir F' G' U := by
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg₂ (· * ·) (along_congr h h' hf (horizontalDir_skew i j) U)
      (along_congr k k' hg (horizontalDir_skew i j) U)

theorem pairing_flag (h : ContDiff ℝ 2 F) (k : ContDiff ℝ 2 G)
    (hi : invariant F) (ki : invariant G) {U V : Frame n} (he : flag U = flag V) :
    pairing horizontalDir F G U = pairing horizontalDir F G V := by
  obtain ⟨z,rfl⟩ := (samePhases_iff U V).mp ((flag_eq_iff _ _).mp he)
  rw [pairing_congr h k (translate_smooth h (phaseMatrix z)) (translate_smooth k (phaseMatrix z))
    (fun W => hi W _ (flag_phase W z).symm) (fun W => ki W _ (flag_phase W z).symm) U]
  unfold pairing
  simp only [along_translate (h.differentiable (by norm_num)),along_translate (k.differentiable (by norm_num))]
  exact horizontal_rotate_sum z (tensor F G (U * phaseMatrix z))

end FlagAreas.Normal
