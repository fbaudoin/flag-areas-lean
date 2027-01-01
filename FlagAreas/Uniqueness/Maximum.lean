module

public import FlagAreas.Construction.Derivative

/-! A parabolic maximum principle using only the time derivative at spatial maxima. -/

open Filter Topology Set

@[expose] public noncomputable section

namespace FlagAreas.Uniqueness

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {t : ℝ}

theorem maximum {f : ℝ → X → ℝ}
    (hc : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (h0 : ∀ x, f 0 x ≤ 0)
    (hd : ∀ u, 0 < u → ∀ x, (∀ y, f u y ≤ f u x) →
      ∃ d : ℝ, HasDerivAt (fun v => f v x) d u ∧ d ≤ 0)
    (ht : 0 ≤ t) (x : X) : f t x ≤ 0 := by
  have H (ε : ℝ) (hε : 0 < ε) : f t x ≤ ε * t := by
    let g (z : ℝ × X) := f z.1 z.2 - ε * z.1
    have hsub : (Icc 0 t ×ˢ (univ : Set X)) ⊆ Ici 0 ×ˢ univ := fun _ hz => ⟨hz.1.1,hz.2⟩
    have hg : ContinuousOn g (Icc 0 t ×ˢ univ) :=
      (hc.mono hsub).sub
        (continuous_const.mul continuous_fst).continuousOn
    obtain ⟨⟨u,y⟩,hu,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
      ⟨(t,x),⟨ht,le_rfl⟩,mem_univ _⟩ hg
    have he : g (t,x) ≤ g (u,y) := hm ⟨⟨ht,le_rfl⟩,mem_univ _⟩
    rcases (show 0 ≤ u from hu.1.1).eq_or_lt with rfl | hu'
    · simpa [g] using he.trans (show g (0,y) ≤ 0 by simpa [g] using h0 y)
    obtain ⟨d,hder,hneg⟩ := hd u hu' y (fun z => by linarith [
      (show f u z - ε*u ≤ f u y - ε*u from hm (show (u,z) ∈ Icc 0 t ×ˢ univ from ⟨hu.1,mem_univ _⟩))])
    have hlim := (hder.sub ((hasDerivAt_id' u).const_mul ε)).tendsto_slope.mono_left
      (nhdsLT_le_nhdsNE u)
    have hnon : 0 ≤ d - ε * 1 := by
      apply ge_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hu')] with v hv hv'
      have hvu : v < u := hv
      have hb : g (v,y) ≤ g (u,y) := hm ⟨⟨le_of_lt (show 0 < v from hv'),
        hvu.le.trans hu.1.2⟩,mem_univ _⟩
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr hb) (sub_nonpos.mpr hvu.le)
    linarith
  have hlim : Tendsto (fun ε : ℝ => ε * t) (𝓝[>] 0) (𝓝 (0 * t)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
  simpa using ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono H)

open FlagAreas.Construction
open scoped BigOperators

variable {I : Type*} [Fintype I] [Nonempty I]

structure Evolution (J : ℕ → X → I → X) (f : ℝ → X → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ)
  deriv : ∀ t, 0 < t → ∀ x, ∃ d : ℝ, HasDerivAt (fun v => f v x) d t ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |(𝔼 i, f t (J n x i)) - f t x - mesh n * d| ≤ ε * mesh n

theorem Evolution.compare {J : ℕ → X → I → X} {f g : ℝ → X → ℝ}
    (hf : Evolution J f) (hg : Evolution J g) (h0 : ∀ x, f 0 x ≤ g 0 x)
    (ht : 0 ≤ t) (x : X) : f t x ≤ g t x := by
  refine sub_nonpos.mp (maximum (f := fun t x => f t x - g t x) (hf.cont.sub hg.cont)
    (fun x => sub_nonpos.mpr (h0 x)) ?_ ht x)
  intro u hu y hm
  obtain ⟨p,hp,hp'⟩ := hf.deriv u hu y
  obtain ⟨q,hq,hq'⟩ := hg.deriv u hu y
  refine ⟨p-q,hp.sub hq,?_⟩
  by_contra! h
  have he : 0 < (p-q)/4 := by positivity
  obtain ⟨n,hn,hn'⟩ := ((hp' _ he).and (hq' _ he)).exists
  have ha := Finset.expect_le (s := Finset.univ) Finset.univ_nonempty
    (fun i _ => hm (J n y i))
  rw [Finset.expect_sub_distrib] at ha
  rw [abs_le] at hn hn'
  linarith [mul_pos (mesh_pos n) h]

end FlagAreas.Uniqueness
