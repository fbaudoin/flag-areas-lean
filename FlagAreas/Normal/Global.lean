module

public import FlagAreas.Normal.Chart
public import FlagAreas.Normal.Action
public import FlagAreas.Normal.Borel

/-! Existence and uniqueness from every deterministic flag, including the chart boundary. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

open Construction

theorem exists_diffusion [NeZero n] (W : FullFlag n) :
    ∃ (P : ProbabilityMeasure (Sample n)) (X : ℝ → Sample n → FullFlag n),
      Diffusion (P : Measure (Sample n)) (history (P : Measure (Sample n))) X ∧
        ∀ᵐ x ∂(P : Measure _), X 0 x = W := by
  obtain ⟨P,U,p,hi,hp⟩ := matrix_solution (rep W) direction_skew
  exact ⟨P,projection U,project p hp (.inl rfl),
    hi.mono fun _ hx => (congrArg flag hx).trans (flag_rep W)⟩

theorem Diffusion.meas (p : Diffusion P ℱ X) :
    Measurable (Affine.flags X) :=
  Measurable.of_eval fun t => (p.adapted t).mono (ℱ.le _) le_rfl

def actionPath (A : Frame n) (w : ℝ≥0 → FullFlag n) (t : ℝ≥0) := act A (w t)

theorem actionPath_meas (A : Frame n) : Measurable (actionPath A) :=
  Measurable.of_eval fun t => (act_meas A).comp (measurable_pi_apply t)

theorem Diffusion.unmove (p : Diffusion P ℱ X) (A : Frame n) :
    (P.map (Affine.flags (moved A X))).map (actionPath A⁻¹) = P.map (Affine.flags X) := by
  rw [Measure.map_map (actionPath_meas _) (p.move A).meas]
  congr 1
  funext x t
  exact act_inv A _

variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure Ω'}
    {ℱ' : Filtration ℝ≥0 m'} {Y : ℝ → Ω' → FullFlag n}

theorem fixed_law [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hn : 2 ≤ n) (p : Diffusion P ℱ X) (q : Diffusion Q ℱ' Y)
    (hi : ∀ᵐ x ∂P, X 0 x = W) (hj : ∀ᵐ y ∂Q, Y 0 y = W) :
    P.map (Affine.flags X) = Q.map (Affine.flags Y) := by
  let r : Fin n := ⟨0,by omega⟩
  obtain ⟨A,hA⟩ := transitive W r
  have hx : ∀ᵐ x ∂P, moved A X 0 x = act A W := hi.mono fun _ h => congrArg (act A) h
  have hy : ∀ᵐ x ∂Q, moved A Y 0 x = act A W := hj.mono fun _ h => congrArg (act A) h
  have E := Affine.flag_law ((p.move A).affine hn hA hx) ((q.move A).affine hn hA hy)
    ((Affine.initial_map hx r).trans (Affine.initial_map hy r).symm)
  rw [← p.unmove A,← q.unmove A,E]

end FlagAreas.Normal
