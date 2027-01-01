module

public import FlagAreas.Surface.Transition

/-! The diagonal heat kernel and winding probabilities with spherical normalization. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Surface

variable {n : ℕ} {u : Coord n} {μ : Measure (Coord n)}

open UnitAddTorus Period Loop
open scoped Pointwise

open Pinned

variable {z : Row n}

open Bridge

variable {b t : ℝ}

def kernel (b t : ℝ) (z w : Row n) :=
  Period.kernel b t (masses z) (masses w) (step z w)

def regularSphere (n : ℕ) := {w : Row n | inside (masses w)}

theorem diagonal_cont (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside (masses z)) (hz : ∀ i, z i ≠ 0) :
    ContinuousWithinAt (kernel b t z) (regularSphere n) z := by
  have hc : ContinuousAt (step z) z := by
    refine continuousAt_pi.mpr fun i => continuousAt_const.mul ?_
    have h : z i / z i ∈ Complex.slitPlane := by simp [div_self (hz i)]
    exact (Complex.continuousAt_arg h).comp (f := fun w : Row n => w i / z i)
      ((continuous_apply i).continuousAt.div_const _)
  have hm : Continuous (masses (n := n)) := by unfold masses;fun_prop
  let f (w : Row n) := (masses w,step z w)
  exact (Loop.kernel_cont hn hb ht hx (f z) hx).comp (f := f)
    (show ContinuousAt f z from hm.continuousAt.prodMk_nhds hc).continuousWithinAt (fun _ hw => hw)

theorem diagonal_pos (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside (masses z)) (hz : ∀ i, z i ≠ 0) :
    0 < kernel b t z z := by
  rw [kernel,step_self hz]
  exact Period.kernel_pos hn hb ht hx hx

/-- A single diffusion law for all positive durations. The denominator is the
diagonal value of a transition density relative to normalized sphere volume. -/
theorem sphere (hn : 2 ≤ n) (hb : b ≠ 0) (hz : OnSphere z) (hne : ∀ i, z i ≠ 0) :
    ∃ (R : ProbabilityMeasure (Path n)) (μ : Measure (Coord n)),
      Source b z R ∧ Reference μ ∧ ∀ T, 0 < T →
        (R : Measure (Path n)).map (position T) =
          (normalized n).withDensity (fun w => ENNReal.ofReal (kernel b T z w)) ∧
        ContinuousWithinAt (kernel b T z) (regularSphere n) z ∧ 0 < kernel b T z z ∧
        LoopLaw (bridge μ b T z R) b T z ∧
        ∀ k : WindingIndex n, (bridge μ b T z R).real
          {w | wind (loop (T/2)) T w = radians (grid k)} =
          (2*π)^n * Spectral.transition 0 (masses z) (masses z) T *
            pdf b T (masses z) (masses z) (radians (grid k)) / kernel b T z z := by
  obtain ⟨R,μ,p,ref,h⟩ := Pinned.sphere hn hb hz hne
  have hx : inside (masses z) := ⟨fun i => pow_pos (norm_pos_iff.mpr (hne i)) _,hz⟩
  refine ⟨R,μ,p,ref,fun T ht => ⟨transition hn hb ht hz hne p,diagonal_cont hn hb ht hx hne,
    diagonal_pos hn hb ht hx hne,h T ht,?_⟩⟩
  intro k
  rw [(h T ht).formula,kernel,step_self hne]
  rfl

end FlagAreas.Surface
