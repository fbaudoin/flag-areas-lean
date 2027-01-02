module

public import FlagAreas.Scaling.Grid

/-! Cauchy increments for global flags and Berger windings. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Gaussian
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Scaling

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {B : Cov n} {S T : ℝ≥0} {f : Ω → ℂ} {u : Coord n} {b : ℝ}
    [IsProbabilityMeasure P]

variable {d : ℕ} {τ : ℕ → ℝ≥0} {U : ℝ → Ω → Frame n} {V : Frame n}
    {r : Fin n} {a : Coord n} {X : ℝ → Ω → FullFlag n}

theorem of_chart (hn : 2 ≤ n) (p : ChartModel P ℱ U r B a)
    (dynkin : ∀ (j : Fin n) (k : ℕ) (t : ℝ), 0 < t →
      HasDerivAt (radialMoment P (massPath (rowPath U r)) j (k + 1))
        (∫ ω, radialGenerator (n - 1 : ℝ) (fun y => (1 - y) ^ (k + 1))
          (massPath (rowPath U r) t ω j) ∂P) t) :
    Model P ℱ (massPath (rowPath U r)) (wind (rowPath U r)) B := by
  refine ⟨p.interior,wind_adapted (fun t j => p.cont.entry t r j),?_,phase_tests p⟩
  have box (t : ℝ) (ht : 0 < t) :
      ∀ᵐ ω ∂P, ∀ j, massPath (rowPath U r) t ω j ∈ Icc (0:ℝ) 1 :=
    .of_forall fun _ _ => weights_mem _ _ _
  have hd : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n from hn))
  exact avoidsBoundary_of_moments p.interior.radial box hd
    (fun j => moments_of_generator p.interior.radial box j (dynkin j))

theorem sphere (hn : 2 ≤ n) (p : Berger.Model b P ℱ U)
    (hv : InChart V r) (init : ∀ᵐ ω ∂P, U 0 ω = V)
    (hτ : Monotone τ) (d : ℕ) :
    Tendsto (fun t => P.toProbabilityMeasure.map (scaled (wind (rowPath U r)) τ d t))
      atTop (𝓝 (target n τ d)) :=
  (of_chart hn (p.charts hn hv init) (p.equations hn hv init).powers).grid hn hτ d

theorem flag (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r)
    (s : Area.IsArea P r (Area.flagCoordinates X r) A)
    (c : ∀ᵐ ω ∂P, ContinuousOn (fun t => A t ω) (Ici 0))
    (hτ : Monotone τ) (d : ℕ) :
    Tendsto (fun t => P.toProbabilityMeasure.map (scaled A τ d t))
      atTop (𝓝 (target n τ d)) := by
  obtain ⟨a,h⟩ := Immersion.reconstruct hn p hi
  have e := h.identify p (p.random_affine hi) s c
  have H := of_chart hn h.model (fun j k t ht => by
    have H := h.problem.radial (fun V => horizontal_data V r) j
      (fun s => (1 - s) ^ (k+1)) (by fun_prop)
    exact (H.dynkin (h.model.interior.power_test _ j k) t ht.le).hasDerivAt (Ici_mem_nhds ht))
  apply (H.grid hn hτ d).congr'
  refine .of_forall fun t => ?_
  apply Subtype.ext
  change P.map (scaled (wind (rowPath (Immersion.recovered a r X) r)) τ d t) = P.map (scaled A τ d t)
  apply Measure.map_congr
  filter_upwards [e] with ω hw
  unfold scaled
  congr 1
  funext i
  rw [hw _ (clock _ t).coe_nonneg,hw _ (clock _ t).coe_nonneg]

end FlagAreas.Scaling
