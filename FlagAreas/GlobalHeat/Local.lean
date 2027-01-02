module

public import FlagAreas.Spherical.Support

/-! Continuity of the heat kernel even across the cut of the angular coordinates. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.GlobalHeat

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge Spectral
open scoped FlagAreas.Normal
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}

theorem short (hz : z ∈ regularSphere n) : ContinuousAt (step z) z := by
  refine continuousAt_pi.mpr fun i => continuousAt_const.mul ?_
  have h : z i / z i ∈ Complex.slitPlane := by simp [div_self (Doob.nonzero hz i)]
  exact (Complex.continuousAt_arg h).comp (f := fun w : Row n => w i / z i)
    ((continuous_apply i).continuousAt.div_const _)

set_option maxHeartbeats 600000 in
theorem angle (hz : z ∈ regularSphere n) (hw : w ∈ regularSphere n) :
    ContinuousWithinAt (fun p : Row n × Row n => wrap (step p.1 p.2))
      (regularSphere n ×ˢ regularSphere n) (z,w) := by
  let f (p : Row n × Row n) :=
    wrap (step w p.2) + wrap (step z w) - wrap (step z p.1)
  have he (v u : Row n) (hv : v ∈ regularSphere n) (hu : u ∈ regularSphere n) :
      wrap (step v u) = f (v,u) := by
    unfold f
    rw [Doob.cocycle hz hw hu,eq_sub_iff_add_eq]
    exact Doob.cocycle hz hv hu
  have hc : ContinuousAt f (z,w) :=
    by
      have hw' : ContinuousAt (fun p : Row n × Row n => wrap (step w p.2)) (z,w) :=
        (wrap_cont n).continuousAt.comp (f := fun p : Row n × Row n => step w p.2) ((short hw).comp (x := (z,w)) (f := @Prod.snd (Row n) (Row n)) continuous_snd.continuousAt)
      have hz' : ContinuousAt (fun p : Row n × Row n => wrap (step z p.1)) (z,w) :=
        (wrap_cont n).continuousAt.comp (f := fun p : Row n × Row n => step z p.1) ((short hz).comp (x := (z,w)) (f := @Prod.fst (Row n) (Row n)) continuous_fst.continuousAt)
      exact (hw'.add (continuousAt_const (y := wrap (step z w)))).sub hz'
  exact hc.continuousWithinAt.congr (fun _ hp => he _ _ hp.1 hp.2) (he _ _ hz hw)

theorem local_cont (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) :
    ContinuousOn (Function.uncurry (Surface.kernel (n := n) b t))
      (regularSphere n ×ˢ regularSphere n) := by
  rintro ⟨z,w⟩ ⟨hz,hw⟩
  let l := 𝓝[regularSphere n ×ˢ regularSphere n] (z,w)
  have hm : Continuous (masses (n := n)) := by unfold masses;fun_prop
  have hx : Tendsto (fun p : Row n × Row n => masses p.1) l (𝓝 (masses z)) :=
    (hm.comp continuous_fst).continuousWithinAt
  have hy : Tendsto (fun p : Row n × Row n => masses p.2) l (𝓝 (masses w)) :=
    (hm.comp continuous_snd).continuousWithinAt
  have he : ∀ᶠ p in l, p ∈ regularSphere n ×ˢ regularSphere n := self_mem_nhdsWithin
  have H := transition_limit (u := (0 : Coord n)) (by omega) tendsto_const_nhds hx hy
    tendsto_const_nhds ht (he.mono fun _ h => Dirichlet.inside.simplex h.1)
      (he.mono fun _ h => Dirichlet.inside.simplex h.2)
  let f (p : Row n × Row n) (k : WindingIndex n) :=
    phi b t (masses p.1) (masses p.2) (frequency k) * mFourier (-k) (wrap (step p.1 p.2))
  have hf : Tendsto (fun p => ∑' k, f p k) l (𝓝 (∑' k, f (z,w) k)) := by
    refine tendsto_tsum_of_dominated_convergence (f := f) (envelope_sum n hb ht) ?_ ?_
    · intro k
      exact (phi_limit hn tendsto_const_nhds tendsto_const_nhds hx hy tendsto_const_nhds
        hz hw ht (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)).mul
          (((mFourier (-k)).continuous.continuousAt.tendsto).comp (angle hz hw))
    filter_upwards [he] with p hp k
    simpa [f,char_norm] using phi_bound hn hp.1 hp.2 ht b (frequency k)
  simp only [ContinuousWithinAt,Function.uncurry_apply_pair,Function.uncurry_def,
    Surface.kernel,Period.kernel,wrapped,series,coefficient,mul_assoc,tsum_mul_left]
  exact (H.ofReal.mul hf).re

end FlagAreas.GlobalHeat
