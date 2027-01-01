module

public import FlagAreas.Bridge.Law

/-! Continuity of the radial bridge density in both endpoints, time, speed and winding. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Bridge

variable {n : ℕ} {u x y : Coord n} {r b t s : ℝ}

theorem phi_symm (b t : ℝ) (x y : Coord n) : phi b t x y = phi b t y x := by
  funext v
  rw [phi,phi,ratio_symm]

theorem pdf_symm (b t : ℝ) (x y : Coord n) : pdf b t x y = pdf b t y x := by
  rw [pdf,pdf,phi_symm]

theorem pdf_even (b t : ℝ) (x y : Coord n) (v : State n) :
    pdf b t x y (-v) = pdf b t x y v := by
  unfold pdf Inversion.inverse
  have he (u : State n) : Inversion.wave (-v) u * phi b t x y (Inversion.scale u) =
      (starRingEnd ℂ) (Inversion.wave v u * phi b t x y (Inversion.scale u)) := by
    simp [Inversion.wave,phi,map_ofNat,← Complex.exp_conj,inner_neg_left]
  simp_rw [he,integral_conj]
  simp

theorem pdf_limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {B T : α → ℝ} {X Y : α → Coord n} {V : α → State n} {v : State n} (hn : 2 ≤ n)
    (hb : Tendsto B l (𝓝 b)) (ht : Tendsto T l (𝓝 t)) (hx : Tendsto X l (𝓝 x))
    (hy : Tendsto Y l (𝓝 y)) (hv : Tendsto V l (𝓝 v))
    (h : inside x) (g : inside y) (hp : 0 < t) (h0 : b ≠ 0)
    (sx : ∀ᶠ z in l, inside (X z)) (sy : ∀ᶠ z in l, inside (Y z)) :
    Tendsto (fun z => pdf (B z) (T z) (X z) (Y z) (V z)) l (𝓝 (pdf b t x y v)) := by
  let F (z : α) (w : State n) := Inversion.wave (V z) w *
    phi (B z) (T z) (X z) (Y z) (Inversion.scale w)
  let f (w : State n) := Inversion.wave v w * phi b t x y (Inversion.scale w)
  have he := Winding.integrable_envelope (n := n) (show b/2 ≠ 0 by positivity) (half_pos hp)
  have ht' := ht.eventually (le_mem_nhds (half_lt_self hp))
  have hb' := (hb.pow 2).eventually (le_mem_nhds (show (b/2)^2 < b^2 by
    nlinarith [sq_pos_of_ne_zero h0]))
  refine Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_integral_filter_of_dominated_convergence (F := F) (f := f) _ ?_ ?_ he ?_)
  · filter_upwards [sx,sy,ht'] with z hz hz' htz
    have hc := phi_cont hn hz hz' ((half_pos hp).trans_le htz) (B z)
    exact (show Continuous (F z) by unfold F Inversion.wave Inversion.scale;fun_prop).aestronglyMeasurable
  · filter_upwards [sx,sy,ht',hb'] with z hz hz' htz hbz
    filter_upwards with w
    unfold F
    rw [norm_mul,Inversion.wave_norm,one_mul]
    apply (phi_bound hn hz hz' ((half_pos hp).trans_le htz) (B z) _).trans
    unfold Winding.envelope Berger.floorRate
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    have ht0 := (half_pos hp).trans_le htz
    gcongr
  · filter_upwards with w
    have hw : Continuous (fun v : State n => Inversion.wave v w) := by
      unfold Inversion.wave;fun_prop
    exact ((hw.tendsto v).comp hv).mul
      (phi_limit hn hb ht hx hy tendsto_const_nhds h g hp sx sy)

theorem at_zero (hn : 2 ≤ n) (hx : inside x) (hy : inside y) (ht : 0 < t) (hb : b ≠ 0) :
    0 < pdf b t x y 0 := by
  let f (v : State n) := (phi b t x y (Inversion.scale v)).re
  have hc : Continuous f := Complex.continuous_re.comp ((phi_cont hn hx hy ht b).comp
    (by unfold Inversion.scale;fun_prop))
  have hp (v : State n) : 0 < f v := by
    unfold f phi ratio
    rw [Complex.ofReal_re]
    exact div_pos (joint_pos hn _ hx hy _ ht) (joint_pos hn _ hx hy _ ht)
  have he : pdf b t x y 0 = ∫ v, f v := by
    unfold pdf Inversion.inverse f
    simp only [Inversion.wave,inner_zero_left,Complex.ofReal_zero,mul_zero,
      Complex.exp_zero,one_mul]
    exact (integral_re (integrable hn hx hy ht hb)).symm
  rw [he]
  exact integral_pos_of_integrable_nonneg_ne_zero hc (integrable hn hx hy ht hb).re
    (fun v => (hp v).le) (hp 0).ne'

theorem density_cont (hn : 2 ≤ n) :
    ContinuousOn (fun p : ℝ × ℝ × Coord n × Coord n × State n =>
        pdf p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      {p | p.1 ≠ 0 ∧ 0 < p.2.1 ∧ inside p.2.2.1 ∧ inside p.2.2.2.1} := by
  intro p hp
  exact pdf_limit hn continuous_fst.continuousWithinAt
    (continuous_fst.comp continuous_snd).continuousWithinAt
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousWithinAt
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousWithinAt
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousWithinAt
    hp.2.2.1 hp.2.2.2 hp.2.1 hp.1 (eventually_mem_nhdsWithin.mono fun _ h => h.2.2.1)
    (eventually_mem_nhdsWithin.mono fun _ h => h.2.2.2)

end FlagAreas.Bridge
