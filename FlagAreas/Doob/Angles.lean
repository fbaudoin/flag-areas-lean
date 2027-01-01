module

public import FlagAreas.Doob.Transition

/-! Composition and reversal of angular displacements on the regular sphere. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Doob

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}

theorem cocycle (hz : z ∈ regularSphere n) (hw : w ∈ regularSphere n)
    (hy : y ∈ regularSphere n) :
    wrap (step w y) + wrap (step z w) = wrap (step z y) := by
  apply Surface.vector_inj (nonzero hz) hy
  change _ = vector z (polar z y)
  rw [Surface.vector_polar (nonzero hz)]
  funext i
  have H := congrFun (Surface.vector_polar (nonzero hw) y) i
  have G := congrFun (Surface.vector_polar (nonzero hz) w) i
  simp only [vector,polar,masses,Real.sqrt_sq (norm_nonneg _),Complex.ofReal_div] at H G
  simp only [vector,masses,Real.sqrt_sq (norm_nonneg _),Complex.ofReal_div,Surface.phase_add]
  have hw' := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nonzero hw i))
  calc
    _ = (↑‖y i‖ / ↑‖w i‖ : ℂ) * phase (wrap (step w y)) i *
        (↑‖w i‖ / ↑‖z i‖ * phase (wrap (step z w)) i * z i) := by
          have hz' := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nonzero hz i))
          field_simp
    _ = _ := by rw [G,H]

theorem reverse_angle (hz : z ∈ regularSphere n) (hw : w ∈ regularSphere n) :
    wrap (step w z) = wrap (-step z w) := by
  have H := cocycle hz hw hz
  rw [step_self (nonzero hz),show wrap (0 : Coord n) = 0 by ext i;simp [wrap]] at H
  rw [eq_neg_of_add_eq_zero_left H]
  ext i
  simp [wrap]

theorem symmetric (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hz : z ∈ regularSphere n) (hw : w ∈ regularSphere n) :
    density b t w z = density b t z w := by
  have H := pointwise hn hb ht hw hz (-step z w)
  have G := pointwise hn hb ht hz hw (step z w)
  have he : Period.kernel b t (masses w) (masses z) (-step z w) =
      Period.kernel b t (masses z) (masses w) (step z w) := by
    rw [← H.tsum_eq,← G.tsum_eq,← (Equiv.neg (WindingIndex n)).tsum_eq]
    apply tsum_congr
    intro k
    rw [Equiv.neg_apply,show grid (-k) = -grid k by ext i;simp [Period.grid],
      ← neg_add,turns_symm]
  unfold density Surface.kernel Period.kernel
  rw [reverse_angle hz hw]
  exact congrArg ENNReal.ofReal he


theorem difference (hz : z ∈ regularSphere n) (hy : y ∈ regularSphere n)
    {x : Coord n} (hx : inside x) (v : Coord n) :
    wrap (step (vector z (x,wrap v)) y) = wrap (step z y - v) := by
  have hw : vector z (x,wrap v) ∈ regularSphere n := by
    change inside (masses _)
    rwa [Surface.vector_masses (nonzero hz) _ hx]
  have H := cocycle hz hw hy
  have H' := congrArg Prod.snd (Surface.polar_vector (nonzero hz) (x,wrap v) hx)
  change wrap (step z (vector z (x,wrap v))) = wrap v at H'
  rw [H'] at H
  rw [← eq_sub_iff_add_eq.mpr H |>.symm]
  ext i
  simp [wrap]

theorem onward (hz : z ∈ regularSphere n) (hy : y ∈ regularSphere n)
    {x : Coord n} (hx : inside x) (v : Coord n) (b s : ℝ) :
    density b s (vector z (x,wrap v)) y =
      ENNReal.ofReal (Period.kernel b s x (masses y) (step z y - v)) := by
  unfold density Surface.kernel Period.kernel
  rw [Surface.vector_masses (nonzero hz) _ hx,difference hz hy hx]

end FlagAreas.Doob
