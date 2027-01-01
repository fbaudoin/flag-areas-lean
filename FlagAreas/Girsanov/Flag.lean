module

public import FlagAreas.PolarArea
public import FlagAreas.Girsanov.Equations
public import FlagAreas.Change.Events

/-! Simultaneous construction of the polar Brownian motion and all its finite-horizon tilts. -/

open Filter Topology MeasureTheory Set
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas

open Geometry Area Construction SkewProduct

variable {n : ℕ} {r : Fin n}

/-- The same paths give the polar equations in §3 and the family of
shifted Jacobi equations in §4.3 for every Fourier parameter. -/
theorem tilted_flag_sde (hn : 2 ≤ n) (W : FullFlag n) (hw : ∀ j, 0 < W.weights r j) :
    ∃ (P : SkewProduct.Law n) (ℱ : Hist n) (U : ℝ → Sample n → Frame n)
      (Y : Driver.Noise n (Sample n)),
      MatrixProblem horizontalDir P ℱ U ∧ ContinuousFrame P ℱ U ∧
      WithArea P ℱ r W (projection U) (wind (rowPath U r)) ∧
      Polar.Equations P ℱ r U Y (Driver.off n) ∧
      ConditionalArea P (W.weights r) (massPath (rowPath U r)) (wind (rowPath U r)) ∧
      ∀ u : Coord n, Change.Model P ℱ (massPath (rowPath U r)) 0 u (W.weights r) ∧
        ∀ T, 0 ≤ T → Girsanov.System r u
          (Change.tilted P 0 u (W.weights r) (massPath (rowPath U r)) T)
          ℱ U (Girsanov.driver r u U Y) T := by
  obtain ⟨P,ℱ,_,_,U,B,Y,hB,_,hY,hp,rfl,rfl,e,h,_,_,_,_,hc,_⟩ := polar_flag_sde hn W hw
  have H : ∀ᵐ ω ∂(P : Measure _), InChart (U 0 ω) r ∧
      liftMatrix (W.chart r) 0 = U 0 ω ∧ projection U 0 ω = W := by
    filter_upwards [h.initial,e] with ω hω he
    exact ⟨(he 0 le_rfl).1,by simpa only [hω,wind_zero] using (he 0 le_rfl).2,hω⟩
  obtain ⟨x,hx⟩ := H.exists
  have i : ∀ᵐ ω ∂(P : Measure _), U 0 ω = U 0 x :=
    H.mono fun _ hy => Subtype.ext (hy.2.1.symm.trans hx.2.1)
  have he : flagWeights (projection U) r = massPath (rowPath U r) := by
    funext s ω
    rw [flagWeights,projection,flag_weights]
    rfl
  rw [he] at hc
  refine ⟨P,ℱ,U,Y,hp,hB.continuous,h,hY,hc,fun u => ?_⟩
  rw [← hx.2.2,projection,flag_weights]
  have q := Change.horizontal hp hn hx.1 hB.continuous i u
  exact ⟨q,fun T ht => Girsanov.system r u hY hB.continuous hp hx.1 i q ht⟩

end FlagAreas
