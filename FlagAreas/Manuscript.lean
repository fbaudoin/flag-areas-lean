module

public import FlagAreas.Manuscript.History
public import FlagAreas.Manuscript.Rotation
public import FlagAreas.Manuscript.Cylindrical
public import FlagAreas.Manuscript.Speeds

/-!
# Stochastic areas on the complete flag manifold

Import this file for the results in manuscript order (see the root Manuscript.lean).
The realization below makes the probability space and the common choice of area
explicit. Theorems taking a prescribed diffusion do not require this construction.
-/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area
open FlagAreas.Dirichlet FlagAreas.Endpoint FlagAreas.Construction
open scoped NNReal Matrix.Norms.Operator FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Manuscript

variable {n : ℕ} {r : Fin (n+1)} {W : FullFlag (n+1)}

/-- A single realization from every interior flag. The same continuous
adapted area works for every partition scheme, the joint martingale
problem, the endpoint transform and the independent Cauchy limit. -/
theorem realization (hn : 0 < n) (hw : W ∈ Normal.interior r) :
    ∃ (μ : ProbabilityMeasure (Sample (n+1)))
      (X : ℝ → Sample (n+1) → FullFlag (n+1)) (A : ℝ → Sample (n+1) → State (n+1)),
      let P := (μ : Measure (Sample (n+1)))
      let ℱ := history P
      (∀ᵐ ω ∂P, X 0 ω = W) ∧ WithArea P ℱ r X A ∧
      (∀ D, WithArea P ℱ r X D → ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → A t ω = D t ω) ∧
      (∀ a T, 0 ≤ T → ∀ (M : Mesh T) j,
        TendstoInMeasure P (areaSum a r j X M) atTop (fun ω => A T ω j)) ∧
      JointProblem P ℱ (flagWeights X r) A ∧
      (∀ t, 0 < t → ∀ u, let Y := flagWeights X r t
         P[fun ω => phase u (A t ω) | given Y] =ᵐ[P]
           fun ω => ↑(transform u (W.weights r) (Y ω) t)) ∧
      Tendsto (fun t : ℝ => μ.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw (n+1))) ∧
      IndependentCauchy (limitLaw (n+1)) := by
  obtain ⟨μ,X,p,hi⟩ := Normal.exists_diffusion W
  obtain ⟨A,h⟩ := area_exists hn p (hi.mono fun _ e => e.symm ▸ hw)
  have f := hi.mono fun _ e => congrArg (fun Z : FullFlag (n+1) => Z.weights r) e
  have limit := area_limit hn p h.initial h.integral
  have g := Gaussian.masses_and_areas (by omega) p h.initial f (h.ito hn) h.continuous
    (fun t => (h.adapted t).mono ((history (μ : Measure (Sample (n+1)))).le t) le_rfl)
  exact ⟨μ,X,A,hi,h,fun _ k => h.unique k hn,h.partitions hn,
    g.1,fun _ ht => h.endpoint hn f ht,limit⟩

end FlagAreas.Manuscript
