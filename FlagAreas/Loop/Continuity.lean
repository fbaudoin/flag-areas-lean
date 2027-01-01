module

public import FlagAreas.Loop.Rectangle

/-! Continuity in the radial endpoint and the angular displacement. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Loop

open FlagAreas.Period ProbabilityTheory

variable {n : ℕ} {x y v : Coord n} {b t ε : ℝ}

def domain (n : ℕ) := {p : Coord n × Coord n | inside p.1}

theorem sheet_cont (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hx : inside x)
    (k : WindingIndex n) :
    ContinuousOn (fun p => turns b t x p.1 (p.2 + grid k)) (domain n) := by
  rintro ⟨y,v⟩ (hy : inside y)
  let l := 𝓝[domain n] (y,v)
  have hy' : Tendsto Prod.fst l (𝓝 y) := continuous_fst.continuousWithinAt
  have hv : Continuous (fun p : Coord n × Coord n => radians (p.2 + grid k)) := by
    unfold radians
    fun_prop
  have he : ∀ᶠ p in l, inside p.1 := self_mem_nhdsWithin
  have H := transition_limit (u := (0 : Coord n)) (by omega) tendsto_const_nhds
    tendsto_const_nhds hy' tendsto_const_nhds ht (.of_forall fun _ => hx.simplex)
    (he.mono fun _ h => h.simplex)
  exact (tendsto_const_nhds.mul H).mul (pdf_limit hn tendsto_const_nhds
    tendsto_const_nhds tendsto_const_nhds hy' (hv.continuousWithinAt) hx hy ht hb
    (.of_forall fun _ => hx) he)

theorem kernel_cont (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hx : inside x) :
    ContinuousOn (fun p => Period.kernel b t x p.1 p.2) (domain n) := by
  rintro ⟨y,v⟩ (hy : inside y)
  let l := 𝓝[domain n] (y,v)
  have hy' : Tendsto Prod.fst l (𝓝 y) := continuous_fst.continuousWithinAt
  have he : ∀ᶠ p in l, inside p.1 := self_mem_nhdsWithin
  have H := transition_limit (u := (0 : Coord n)) (by omega) tendsto_const_nhds
    tendsto_const_nhds hy' tendsto_const_nhds ht (.of_forall fun _ => hx.simplex)
    (he.mono fun _ h => h.simplex)
  let f (p : Coord n × Coord n) (k : WindingIndex n) :=
    phi b t x p.1 (frequency k) * mFourier (-k) (wrap p.2)
  have hf : Tendsto (fun p => ∑' k, f p k) l (𝓝 (∑' k, f (y,v) k)) := by
    refine tendsto_tsum_of_dominated_convergence (f := f) (envelope_sum n hb ht) ?_ ?_
    · intro k
      exact (phi_limit hn tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hy'
        tendsto_const_nhds hx hy ht (.of_forall fun _ => hx) he).mul
          (((mFourier (-k)).continuous.comp ((wrap_cont n).comp continuous_snd)).continuousWithinAt)
    filter_upwards [he] with p hp k
    simpa [f,char_norm] using phi_bound hn hx hp ht b (frequency k)
  simp only [ContinuousWithinAt,Period.kernel,wrapped,series,coefficient,mul_assoc,tsum_mul_left]
  exact (H.ofReal.mul hf).re

end FlagAreas.Loop
