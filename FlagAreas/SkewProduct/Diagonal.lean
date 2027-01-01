module

public import FlagAreas.SkewProduct.Column

/-! Differentiating two independent time parameters along their diagonal. -/

open FlagAreas.Berger FlagAreas.Construction
open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.SkewProduct

variable {n : ℕ}


theorem diagonal_deriv {F G : ℝ → ℝ → ℂ} {s t : ℝ} {a : ℂ}
    (ht : s < t) (h : ∀ r, s < r → ∀ u, s < u → HasDerivAt (F r) (G r u) u)
    (hc : ContinuousAt (Function.uncurry G) (t,t))
    (hd : HasDerivAt (fun r => F r t) a t) :
    HasDerivAt (fun r => F r r) (a + G t t) t := by
  have H : Tendsto (fun r => slope (F r) t r) (𝓝[≠] t) (𝓝 (G t t)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ,hδ,hb⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos hε)
    let S := Metric.ball t δ ∩ Ioi s
    have hs : S ∈ 𝓝 t := inter_mem (Metric.ball_mem_nhds _ hδ) (Ioi_mem_nhds ht)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hs, self_mem_nhdsWithin] with r hr hne
    have e : r - t ≠ 0 := sub_ne_zero.mpr hne
    let K (u : ℝ) := F r u - (u-t) • G t t
    have hk (u : ℝ) (hu : u ∈ S) : HasDerivAt K (G r u - G t t) u := by
      simpa only [one_smul,Pi.sub_apply] using! (h r hr.2 u hu.2).sub (((hasDerivAt_id' u).sub_const t).smul_const (G t t))
    have hg (u : ℝ) (hu : u ∈ S) : ‖G r u - G t t‖ ≤ ε/2 := by
      rw [← dist_eq_norm]
      exact (hb (x := (r,u)) (by rw [Prod.dist_eq]; exact max_lt hr.1 hu.1)).le
    have cv : Convex ℝ S := (convex_ball _ _).inter (convex_Ioi _)
    have H := cv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hk u hu).hasDerivWithinAt) hg (mem_of_mem_nhds hs) hr
    have E : slope (F r) t r - G t t = (r-t)⁻¹ • (K r - K t) := by
      rw [slope_def_module]
      simp only [K,sub_self,zero_smul,sub_zero]
      rw [sub_right_comm,smul_sub _ (F r r - F r t),inv_smul_smul₀ e]
    rw [dist_eq_norm,E,norm_smul,norm_inv]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left H (by positivity))
    rw [mul_left_comm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr e),mul_one]
    exact half_lt_self hε
  rw [hasDerivAt_iff_tendsto_slope]
  apply ((hasDerivAt_iff_tendsto_slope.mp hd).add H).congr'
  filter_upwards with r
  simp only [slope_def_module,← smul_add]
  congr 1
  abel

end FlagAreas.SkewProduct
