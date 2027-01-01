module

public import FlagAreas.Normal.Initial
public import FlagAreas.Normal.Reversal

/-! Random initial flags, chart non-exit and simultaneous affine equations. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable [IsProbabilityMeasure P]

theorem Diffusion.random_nonexit (p : Diffusion P ℱ X)
    (init : ∀ᵐ x ∂P, X 0 x ∈ interior r) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → X t x ∈ interior r := by
  have hd : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast r.pos)
  have pos (j : Fin n) : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → 0 < (X t x).weights r j := by
    refine Normal.random_nonexit (Y := fun t x => (X t x).weights r j) hd
      ((weight_cont r j).measurable.comp (p.adapted 0))
      (init.mono fun _ hx => hx j) ?_ (p.problem.barrier r j)
    filter_upwards [p.paths] with x hx
    refine ⟨(weight_cont r j).comp_continuousOn hx,fun t _ => ?_⟩
    obtain ⟨V,hV⟩ := flag_surjective (X t x)
    rw [← hV,flag_weights]
    exact weights_mem _ _ _
  exact (ae_all_iff.mpr pos).mono fun _ hx t ht j => hx j t ht

theorem Diffusion.random_affine (p : Diffusion P ℱ X)
    (init : ∀ᵐ x ∂P, X 0 x ∈ interior r) : FlagDiffusion P ℱ r X :=
  p.affine_of_interior (p.random_nonexit init)

theorem Diffusion.stationary_affine (p : Diffusion P ℱ X) (h : P.map (X 0) = volume n)
    (r : Fin n) : FlagDiffusion P ℱ r X := by
  apply p.random_affine
  apply ae_of_ae_map (p.observed le_rfl).aemeasurable
  rw [h]
  exact volume_inside r

theorem Diffusion.all_charts (p : Diffusion P ℱ X) (h : P.map (X 0) = volume n) :
    ∀ᵐ x ∂P, ∀ r, ∀ t, 0 ≤ t → X t x ∈ interior r := by
  apply ae_all_iff.mpr
  intro r
  exact (p.stationary_affine h r).1

end FlagAreas.Normal
