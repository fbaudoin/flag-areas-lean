module

public import FlagAreas.Pinned.Glue
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The Berger loop winding formula for the midpoint construction of the bridge. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Pinned

open FlagAreas.Period ProbabilityTheory

variable {n : ℕ} {x y v : Coord n} {b t ε : ℝ}

open Geometry Loop Construction
open scoped NNReal Matrix.Norms.Operator

variable {z : Row n}

variable {μ : Measure (Coord n)} {R : Measure (Path n)} [IsProbabilityMeasure R]

def bridge (μ : Measure (Coord n)) (b T : ℝ) (z : Row n)
    (R : Measure (Path n)) [IsProbabilityMeasure R] :=
  join μ b (T/2) (masses z) R (endpoint (T/2))

structure LoopLaw (P : Measure (SamplePair n)) (b T : ℝ) (z : Row n) : Prop where
  probability : IsProbabilityMeasure P
  paths : ∀ᵐ w ∂P, loop (T/2) 0 w = z ∧ loop (T/2) T w = z ∧
    Continuous (fun s => loop (T/2) s w) ∧
    (∀ s, Berger.OnSphere (loop (T/2) s w) ∧ ∀ j, loop (T/2) s w j ≠ 0) ∧
    wind (loop (T/2)) T w = radians (grid (number (T/2) w))
  formula : ∀ k : WindingIndex n, P.real {w | wind (loop (T/2)) T w = radians (grid k)} =
    loopWeight b T (masses z) k

theorem grid_inj (n : ℕ) : Function.Injective (fun k : WindingIndex n => radians (grid k)) := by
  intro k j h
  have H := congrArg revolutions h
  simp only [revolutions_radians] at H
  ext i
  exact Int.cast_injective (α := ℝ) (congrFun H i)

theorem Source.loop_law [IsFiniteMeasure μ] (ref : Reference μ) (hn : 2 ≤ n) (hb : b ≠ 0)
    (hz : Berger.OnSphere z) (hne : ∀ i, z i ≠ 0) (hR : Source b z R) (ht : 0 < t) :
    LoopLaw (bridge μ b t z R) b t z := by
  have hx : inside (masses z) := ⟨fun i => pow_pos (norm_pos_iff.mpr (hne i)) _,hz⟩
  have hh := half_pos ht
  have hm := endpoint_meas (n := n) (t/2)
  have hl := hR.lifted ref _ hh
  have he : ∀ᵐ w ∂bridge μ b t z R, Match z (t/2) w :=
    join_ae ref hn hb hh hx hm hl hR.good
  have hw : ∀ᵐ w ∂bridge μ b t z R,
      wind (loop (t/2)) t w = radians (grid (number (t/2) w)) := by
    filter_upwards [he] with w h
    simpa only [add_halves] using loop_wind hh hne h
  refine ⟨join_prob ref hn hb hh hx,?_,fun k => ?_⟩
  · filter_upwards [he,hw] with w h h'
    refine ⟨by simp [loop,hh.le,h.1.1],?_,loop_cont hne h,fun s => ?_,h'⟩
    · simp [loop,not_le.mpr (half_lt_self ht),h.2.2.1.1]
    exact ⟨(loop_valid h s).1.1,(loop_valid h s).2⟩
  have he' : {w | wind (loop (t/2)) t w = radians (grid k)} =ᵐ[bridge μ b t z R]
      {w | number (t/2) w = k} := by
    filter_upwards [hw] with w h
    simp only [h,(grid_inj n).eq_iff]
  rw [measureReal_congr he']
  simpa only [add_halves,bridge,number] using winding_law ref hn hb hh hx hm hl k

/-- One lifted diffusion law gives pinned loops of all positive durations.
The midpoint is sampled with density proportional to the squared heat kernel,
then two independent conditional paths are drawn and the second reversed. -/
theorem sphere (hn : 2 ≤ n) (hb : b ≠ 0) (hz : Berger.OnSphere z)
    (hne : ∀ i, z i ≠ 0) :
    ∃ (R : ProbabilityMeasure (Path n)) (μ : Measure (Coord n)),
      Source b z R ∧ Reference μ ∧ ∀ T, 0 < T →
        LoopLaw (bridge μ b T z R) b T z := by
  obtain ⟨R,hR⟩ := source_exists hn hb hz hne
  obtain ⟨μ,_,ref⟩ := reference_exists (show 0 < n by omega)
  exact ⟨R,μ,hR,ref,fun _ ht => hR.loop_law ref hn hb hz hne ht⟩

end FlagAreas.Pinned
