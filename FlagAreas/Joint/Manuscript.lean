module

public import FlagAreas.Bundle.Connection
public import FlagAreas.Immersion.System

/-! Sections 4.1 and 4.2 for prescribed flag paths and continuous areas. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry FlagAreas.Area
open scoped NNReal ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas

variable {n : ℕ}

namespace Bundle

/-- All three connection identities for the displayed one-form. -/
theorem connection (U : Frame n) :
    (∀ D : Mat n, ∀ j, (eta U D j : ℂ) =
      (∑ i, (conj (U i j) * D i j - U i j * conj (D i j))) / (2 * I)) ∧
    (∀ (D : Mat n) (z : Torus n),
      eta (U * phaseMatrix z : Frame n) (D * (phaseMatrix z : Mat n)) = eta U D) ∧
    (∀ i j, eta U ((U : Mat n) * angle i) j = if j = i then 1 else 0) ∧
    ∀ A : Mat n, Skew A → (eta U ((U : Mat n) * A) = 0 ↔ Horizontal A) :=
  by
  refine ⟨?_,?_,?_,?_⟩
  · exact form (U : Mat n)
  · exact invariant U
  · exact angular U
  · exact fun A h => kernel U h

end Bundle

open scoped Matrix.Norms.Operator

namespace Joint

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {A : ℝ → Ω → State n}

/-- The lift has the displayed entries simultaneously at all nonnegative times.
The chart convention puts a one in the pivot row. -/
theorem prescribed_lift (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ x ∂P, ContinuousOn (fun t => A t x) (Ici 0)) :
    ∃ U : ℝ → Ω → Frame n, ContinuousFrame P ℱ U ∧ MatrixProblem horizontalDir P ℱ U ∧
      ∀ᵐ x ∂P, A 0 x = 0 ∧ ∀ t, 0 ≤ t → projection U t x = X t x ∧
        ∀ i j, let w := (X t x).chart r
          w r j = 1 ∧ U t x i j = cexp (↑(A t x j) * I) * w i j /
            ↑(Real.sqrt (1 + ∑ k ∈ Finset.univ.erase r, ‖w k j‖ ^ 2)) := by
  obtain ⟨a,h⟩ := Immersion.reconstruct hn p hi
  have he := h.identify p (p.random_affine hi) s c
  refine ⟨_,h.cont,h.problem,?_⟩
  filter_upwards [he,h.projection,h.wind_eq p] with x hx hp hw
  refine ⟨by rw [hx 0 le_rfl,wind_zero],?_⟩
  intro t ht
  obtain ⟨hv,ho,hm⟩ := hp t ht
  refine ⟨ho,?_⟩
  intro i j
  have hz : AffineImage r ((X t x).chart r) := by
    rw [← ho,projection,flag_chart]
    exact chart_image _ hv
  refine ⟨hz.pivot j,?_⟩
  rw [hx t ht,hw t ht,← hz.length_formula j]
  have e := congrArg (fun M : Mat n => M i j) hm
  simp only [SkewProduct.liftMatrix,Matrix.of_apply] at e
  rw [e]
  ring

open Wirtinger

/-- In complex coordinates the real mixed derivative splits into two
Wirtinger terms. The conjugate coefficient changes the sign of i. -/
def displayed (r : Fin n) (F : Space n → ℂ) (z : AffineSpace n) (a : Coord n) : ℂ :=
  let H := fderiv ℝ (fderiv ℝ F) (z,a)
  affineGenerator r (fun w => F (w,a)) z +
    (∑ j, ∑ k, ↑(if j = k then radius r z j else (1:ℝ)) * H (axis j) (axis k)) / 2 +
    ∑ j, let L := (H.flip (axis j)).comp (ContinuousLinearMap.inl ℝ (AffineSpace n) (Coord n))
         ∑ p, let b := if p.1 = r then 0 else
                 if p.2 = j then -I * (1 + ↑(radius r z j)) * z p
                 else I * (z (p.1,j) - z p)
              b * dz L p + conj b * db L p

theorem displayed_eq (r : Fin n) (F : Space n → ℂ) (z : AffineSpace n) (a : Coord n) :
    generator r F z a = displayed r F z a := by
  unfold generator displayed
  dsimp only
  congr 1
  exact Finset.sum_congr rfl fun j _ => mixed_wirtinger r _ z j

theorem prescribed_generator (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ x ∂P, ContinuousOn (fun t => A t x) (Ici 0))
    (ha : ∀ t : ℝ≥0, Measurable[ℱ t] (A t))
    (F : Space n → ℂ) (hf : ContDiff ℝ 2 F) (hs : HasCompactSupport F) :
    LocalTest P ℱ (fun t x => F (state r X A t x))
      (fun t x => Function.uncurry (displayed r F) (state r X A t x)) := by
  obtain ⟨a,h⟩ := Immersion.reconstruct hn p hi
  have e : generator r F = displayed r F := funext fun z => funext (displayed_eq r F z)
  rw [← e]
  exact h.joint p (p.random_affine hi) s c ha F hf hs

end Joint
end FlagAreas
