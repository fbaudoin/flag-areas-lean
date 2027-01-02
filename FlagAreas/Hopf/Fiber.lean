module

public import FlagAreas.Hopf.Lift

/-! A geodesic starting tangent to a fixed-row fiber remains in the fiber. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold
open scoped FlagAreas.Unitary

@[expose] public noncomputable section

namespace FlagAreas.Hopf

open Berger Wirtinger Bundle
open FlagAreas.Metric (dot Covector symbol complexify sharp)
open FlagAreas.Unitary (Tangent velocity axesU)
attribute [local instance] Unitary.tanNormable
attribute [local instance high] Riemann.matrixTopology
variable {n : ℕ} {U : Frame n} {r : Fin n} {z v w : Row n}



open FlagAreas.Unitary (matrix Geodesic rate body)

theorem flow_const {A : Mat n} (h : ((U : Mat n) * A) r = 0) (t : ℝ) :
    flow U A t r = U r := by
  funext j
  have H (s : ℝ) : HasDerivAt (fun t => flow U A t r j) 0 s := by
    have E := entry_deriv (flow_deriv U A s) r j
    have hc : Commute (NormedSpace.exp (s • A)) A := ((Commute.refl A).smul_left s).exp_left
    have Z : (flow U A s * A) r j = 0 := by
      rw [flow,mul_assoc]
      erw [hc.eq]
      rw [← mul_assoc,Matrix.mul_apply]
      simp [h]
    rw [Z] at E
    exact E
  simpa only [flow_zero] using is_const_of_deriv_eq_zero
    (fun s => (H s).differentiableAt) (fun s => (H s).deriv) t 0

theorem totally_geodesic {γ : ℝ → Frame n} (h : Geodesic γ) (a : Tangent (γ 0))
    (ha : deriv (Unitary.matrix ∘ γ) 0 = velocity (γ 0) a) (hp : push (γ 0) r a = 0)
    (t : ℝ) : γ t r = γ 0 r := by
  rw [h.solution t]
  apply flow_const
  rw [Unitary.velocity_rate,ha]
  exact hp

theorem differential (U : Frame n) (r : Fin n) (a : Tangent U) :
    deriv (fun s => Unitary.exponential U (body U a) s r) 0 = push U r a := by
  have H := flow_deriv U (body U a) 0
  rw [flow_zero] at H
  have G := (show HasDerivAt (fun s => flow U (body U a) s r)
    (fun j => ((U : Mat n) * (body U a : Mat n)) r j) 0 from
    hasDerivAt_pi.mpr fun j => entry_deriv H r j)
  change deriv (fun s => flow U (body U a) s r) 0 = velocity U a r
  rw [G.deriv,Unitary.velocity_eq]

end FlagAreas.Hopf
