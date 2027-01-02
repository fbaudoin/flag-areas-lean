module

public import FlagAreas.BergerMetric.Metric
public import FlagAreas.BergerMetric.Projection

/-! Riemannian submersion onto the Berger sphere at speed √2. -/

open Filter Topology Set FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff Manifold RealInnerProductSpace

@[expose] public noncomputable section

namespace FlagAreas.BergerMetric

open Surface (E Sphere row)
open FlagAreas.Metric (dot)
variable {n : ℕ} [NeZero n] {b : ℝ}


local notation "I" => 𝓘(ℝ, Model n)
local notation "J" => 𝓘(ℝ, E n)

open Bundle ContinuousLinearMap

open scoped FlagAreas.Unitary FlagAreas.Normal FlagAreas.Atlas
attribute [local instance high] Riemann.matrixTopology
attribute [local instance] Unitary.tanNormable
local notation "K" => 𝓘(ℝ, Unitary.Lie n)


attribute [local instance] tanNormable

theorem submersion (r : Fin n) (U : Frame n) :
    letI := bundle n Hopf.speed_ne
    Function.Surjective (push r U) ∧
    ∀ a c : Unitary.Tangent U,
      (∀ w, push r U w = 0 → inner ℝ a w = 0) →
      (∀ w, push r U w = 0 → inner ℝ c w = 0) →
      inner ℝ (push r U a) (push r U c) = inner ℝ a c := by
  let := bundle n Hopf.speed_ne
  refine ⟨surjective r U,?_⟩
  intro a c ha hc
  rw [inner_eq Hopf.speed_ne,project_row,push_eq,push_eq]
  exact (Hopf.submersion U r).2 a c (fun w h => ha w ((kernel r U w).mpr h))
    (fun w h => hc w ((kernel r U w).mpr h))

theorem totally_geodesic (r : Fin n) {γ : ℝ → Frame n}
    (h : Unitary.Geodesic γ) (a : Unitary.Tangent (γ 0))
    (ha : deriv (Unitary.matrix ∘ γ) 0 = Unitary.velocity (γ 0) a)
    (hp : push r (γ 0) a = 0) (t : ℝ) : project r (γ t) = project r (γ 0) := by
  apply Subtype.ext
  apply (coords n).injective
  change row (project r (γ t)).val = row (project r (γ 0)).val
  rw [project_row,project_row]
  exact Hopf.totally_geodesic h a ha ((kernel r _ a).mp hp) t

end FlagAreas.BergerMetric
