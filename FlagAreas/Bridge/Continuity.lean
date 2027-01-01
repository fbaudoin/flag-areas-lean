module

public import FlagAreas.Bridge.Kernel
public import FlagAreas.Winding.Main

/-! Continuity of the Fourier ratio in all of its arguments. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Bridge

variable {n : ℕ} {u x y : Coord n} {r b t s : ℝ}

variable {α : Type*} {l : Filter α} {U X Y : α → Coord n} {T R : α → ℝ}

theorem radial_limit (hu : Tendsto U l (𝓝 u)) (hx : Tendsto X l (𝓝 x)) (h : inside x) :
    Tendsto (fun z => radialWeight (U z) (X z)) l (𝓝 (radialWeight u x)) := by
  apply tendsto_finsetProd
  intro i _
  exact (((continuous_apply i).tendsto _).comp hx).rpow
    ((((continuous_apply i).tendsto _).comp hu).abs.div_const 2) (Or.inl (h.1 i).ne')

theorem joint_limit (hn : 0 < n) (hu : Tendsto U l (𝓝 u)) (hx : Tendsto X l (𝓝 x))
    (hy : Tendsto Y l (𝓝 y)) (hr : Tendsto R l (𝓝 r)) (ht : Tendsto T l (𝓝 t))
    (h : inside x) (g : inside y) (hp : 0 < t)
    (sx : ∀ᶠ z in l, inside (X z)) (sy : ∀ᶠ z in l, inside (Y z)) :
    Tendsto (fun z => joint (U z) (X z) (Y z) (R z) (T z)) l (𝓝 (joint u x y r t)) := by
  have H := transition_limit hn hu hx hy ht hp (sx.mono fun _ hz => hz.simplex)
    (sy.mono fun _ hz => hz.simplex)
  have hc := ((base_cont hn continuous_id).tendsto u).comp hu
  exact (((((hr.neg.mul ht).rexp).mul (radial_limit hu hx h)).mul
    (radial_limit hu hy g)).mul H).div hc (base_pos u hn).ne'

theorem ratio_limit (hn : 2 ≤ n) (hu : Tendsto U l (𝓝 u)) (hx : Tendsto X l (𝓝 x))
    (hy : Tendsto Y l (𝓝 y)) (hr : Tendsto R l (𝓝 r)) (ht : Tendsto T l (𝓝 t))
    (h : inside x) (g : inside y) (hp : 0 < t)
    (sx : ∀ᶠ z in l, inside (X z)) (sy : ∀ᶠ z in l, inside (Y z)) :
    Tendsto (fun z => ratio (U z) (X z) (Y z) (R z) (T z)) l (𝓝 (ratio u x y r t)) := by
  have hn' : 0 < n := by omega
  exact (joint_limit hn' hu hx hy hr ht h g hp sx sy).div
    (joint_limit hn' tendsto_const_nhds hx hy tendsto_const_nhds ht h g hp sx sy)
    (joint_pos hn 0 h g 0 hp).ne'

theorem rate_cont (n : ℕ) : Continuous (rate (n := n)) := by
  unfold rate crossTerm
  fun_prop

def phi (b t : ℝ) (x y : Coord n) (v : State n) : ℂ :=
  ↑(ratio v x y (rate v + Berger.correction b v) t)

theorem coords_cont (n : ℕ) : Continuous (fun v : State n => (v : Coord n)) :=
  continuous_pi fun i => PiLp.continuous_apply _ _ i

theorem phi_limit {B : α → ℝ} {V : α → State n} {v : State n} (hn : 2 ≤ n)
    (hb : Tendsto B l (𝓝 b)) (ht : Tendsto T l (𝓝 t))
    (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y)) (hv : Tendsto V l (𝓝 v))
    (h : inside x) (g : inside y) (hp : 0 < t)
    (sx : ∀ᶠ z in l, inside (X z)) (sy : ∀ᶠ z in l, inside (Y z)) :
    Tendsto (fun z => phi (B z) (T z) (X z) (Y z) (V z)) l (𝓝 (phi b t x y v)) := by
  have hu := ((coords_cont n).tendsto v).comp hv
  have hc : Continuous (fun p : ℝ × Coord n => rate p.2 + Berger.correction p.1 p.2) := by
    refine ((rate_cont n).comp continuous_snd).add ?_
    unfold Berger.correction
    fun_prop
  have hr := (hc.tendsto (b,(v : Coord n))).comp (hb.prodMk_nhds hu)
  exact (Complex.continuous_ofReal.tendsto _).comp (ratio_limit hn hu hx hy hr ht h g hp sx sy)

theorem phi_cont (hn : 2 ≤ n) (hx : inside x) (hy : inside y) (ht : 0 < t) (b : ℝ) :
    Continuous (phi b t x y) :=
  continuous_iff_continuousAt.mpr fun _ => phi_limit hn tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds tendsto_const_nhds tendsto_id hx hy ht (.of_forall fun _ => hx)
      (.of_forall fun _ => hy)

theorem exact_phi {F : State n → Coord n → ℂ} {Q : ℝ → ProbabilityMeasure (Coord n)}
    (h : Winding.Exact b t x Q F) (hn : 2 ≤ n) (hx : inside x) (hy : inside y) (ht : 0 < t)
    (v : State n) : F v y = phi b t x y v := by
  obtain ⟨R,g,he⟩ := h.2 v
  rw [he,formula_eq g h.1 (by omega) hx hy ht]
  rfl

end FlagAreas.Bridge
