module

public import FlagAreas.Variation.Flag
public import FlagAreas.Affine.Local
public import FlagAreas.Normal.Typical

/-! Section 3.2. Quadratic covariations and the action of the Laplacian
on arbitrary local extensions in affine coordinates. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas

variable {n : ℕ} {r : Fin n} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → FullFlag n}

open Variation

/-- Each bracket integrates twice the displayed coefficient. The pivot
row r is excluded from both the coordinates and the squared radius. -/
theorem Variation.affine_entries [IsProbabilityMeasure P] (hn : 2 ≤ n)
    (p : Normal.Diffusion P ℱ X) (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r)
    (k j b l : Fin n) (hk : k ≠ r) (hb : b ≠ r) :
    HasBracket P X r (k,j) (b,l) direct conjugate (fun w =>
      (if j = l then 1 else 0) *
        (1 + Complex.ofReal (∑ i ∈ Finset.univ.erase r, ‖w (i,j)‖^2)) *
        ((if k = b then 1 else 0) + w (k,j) * conj (w (b,j)))) ∧
    HasBracket P X r (k,j) (b,l) direct direct (fun w =>
      -(w (k,l) - w (k,j)) * (w (b,j) - w (b,l))) ∧
    HasBracket P X r (k,j) (b,l) conjugate conjugate (fun w =>
      -(conj (w (k,l)) - conj (w (k,j))) * (conj (w (b,j)) - conj (w (b,l)))) := by
  by_cases e : j = l <;>
    simpa [mixedCoeff,pureCoeff,hk,hb,e] using Variation.flag hn p hi (k,j) (b,l)

namespace Normal

variable {W : FullFlag n} {f : FullFlag n → ℂ} {g : AffineSpace n → ℂ}

/-- Any C² extension agreeing on the chart image in a neighborhood
computes the same intrinsic Laplacian. -/
theorem Smooth.affine_laplacian (h : Smooth f) (hw : W ∈ interior r)
    (hg : ContDiffAt ℝ 2 g (Affine.coord r W))
    (he : ∃ δ > 0, ∀ V ∈ interior r, dist (Affine.coord r V) (Affine.coord r W) < δ →
      f V = g (Affine.coord r V)) :
    h.laplacian W = 2 * affineGenerator r g (Affine.coord r W) := by
  obtain ⟨U,rfl⟩ := flag_surjective W
  obtain ⟨δ,hδ,he⟩ := he
  have hu := (in_chart U r).mp hw
  rw [coords_flag] at hg ⊢
  rw [h.lap_of_extension h.eval, ← unitary_affine_generator U r hu hg]
  congr 1
  apply Affine.local_operator (δ := δ) (z := ratios r U) _ hu (by simpa using hδ)
  intro V hv hd
  rw [h.eval]
  have H := he (flag V) ((in_chart V r).mpr hv)
  rw [coords_flag,coords_flag] at H
  exact H hd

/-- The factor 1/2 for the stochastic generator and the local formula for
the geometric Laplacian, on the same diffusion. -/
theorem Diffusion.affine_laplacian [IsProbabilityMeasure P] (p : Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x ∈ interior r) (h : Smooth f) :
    FlagDiffusion P ℱ r X ∧
    LocalTest P ℱ (fun t x => f (X t x)) (fun t x => h.laplacian (X t x) / 2) ∧
    ∀ W ∈ interior r, ∀ g : AffineSpace n → ℂ, ContDiffAt ℝ 2 g (Affine.coord r W) →
      (∃ δ > 0, ∀ V ∈ interior r, dist (Affine.coord r V) (Affine.coord r W) < δ →
        f V = g (Affine.coord r V)) →
      h.laplacian W = 2 * affineGenerator r g (Affine.coord r W) :=
  ⟨p.random_affine hi,p.problem f h,fun _ hw _ hg he => h.affine_laplacian hw hg he⟩

end Normal
end FlagAreas
