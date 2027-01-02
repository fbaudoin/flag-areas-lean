module

public import FlagAreas.Return.Weak

/-! Winding classes under return to arbitrary shrinking sets. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Return

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge Spectral
open scoped FlagAreas.Normal
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}


variable {A : Set (Pinned.Path n)} {E : Set (ℝ≥0 → Row n)} {D : Set (Row n)}
    [IsProbabilityMeasure R]
open Doob (Past history observed)

variable {T : ℝ} {ι : Type*} {l : Filter ι} {B : ι → Set (Row n)}
    {F : SamplePair n → Window n T} {K : Set (Window n T)}


theorem repr_step (z w : Row n) : Period.repr (wrap (step z w)) = step z w := by
  apply repr_wrap
  intro i
  simp only [Loop.step,corner,mem_Ioc]
  rw [lt_inv_mul_iff₀ two_pi_pos,inv_mul_le_iff₀ two_pi_pos]
  constructor
  · linarith [Complex.neg_pi_lt_arg (w i / z i)]
  · linarith [Complex.arg_le_pi (w i / z i)]

theorem sector_cont (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hz : z ∈ regularSphere n) (k : WindingIndex n) :
    ContinuousWithinAt (fun w => sheet b t (masses z) k (polar z w))
      (GlobalHeat.sphereSet n) z := by
  simp only [sheet,Pinned.density,polar,repr_step]
  let f (w : Row n) := (masses w,step z w)
  have hc : ContinuousAt f z := (show Continuous (masses (n := n)) by
    unfold masses;fun_prop).continuousAt.prodMk_nhds (GlobalHeat.short hz)
  have hm : Tendsto f (𝓝[GlobalHeat.sphereSet n] z) (𝓝[domain n] (f z)) := by
    refine tendsto_inf.mpr ⟨hc.continuousWithinAt, tendsto_principal.mpr ?_⟩
    have H : ∀ i, ∀ᶠ u in 𝓝[GlobalHeat.sphereSet n] z, u i ≠ 0 :=
      fun i => (continuous_apply i).continuousWithinAt.eventually
        (eventually_ne_nhds (Doob.nonzero hz i))
    filter_upwards [eventually_all.mpr H,self_mem_nhdsWithin] with u hu hs
    exact ⟨fun i => pow_pos (norm_pos_iff.mpr (hu i)) _,hs⟩
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((sheet_cont hn hb ht hz k (f z) hz).tendsto.comp hm)


theorem sector_limit (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (ht : 0 < t) (h : Shrinks l B z) (k : WindingIndex n) :
    Tendsto (fun i => R.real (position t ⁻¹' B i ∩ sector (endpoint t) k) /
      R.real (position t ⁻¹' B i)) l (𝓝 (loopWeight b t (masses z) k)) := by
  have hn' : 0 < n := by omega
  have := Doob.normalized_prob hn'
  have H := Surface.sector_density hn' ht (Doob.nonzero hz) p k
  let f (w : Row n) := sheet b t (masses z) k (polar z w)
  have hi : ∫⁻ w, f w ∂normalized n ≠ ∞ := by
    rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,← H]
    exact measure_ne_top _ _
  have G := average hn' h ((sheet_meas hn' b t (masses z) k).comp (Surface.polar_meas z))
    (sector_cont hn hb ht hz k) ENNReal.ofReal_ne_top hi
  have hd := ENNReal.toReal_pos (Doob.density_pos hn hb ht hz hz).ne' ENNReal.ofReal_ne_top
  have he : loopWeight b t (masses z) k = (f z).toReal / (Doob.density b t z z).toReal := by
    simp only [f,sheet,Pinned.density,polar,repr_step,Doob.density,Surface.kernel,
      step_self (Doob.nonzero hz),zero_add,ENNReal.toReal_ofReal (turns_nonneg hn hb ht hz hz _),
      ENNReal.toReal_ofReal (kernel_pos hn hb ht hz hz).le,loopWeight]
  rw [he]
  refine (G.div (denominator hn hb p hz ht h) hd.ne').congr' ?_
  filter_upwards [h.pos] with i hi'
  simp only [Pi.div_apply,Function.comp_apply,Measure.real]
  rw [div_div_div_cancel_right₀ (ENNReal.toReal_pos hi'.ne' (measure_ne_top _ _)).ne',
    ← withDensity_apply _ (h.meas i),← H,Measure.map_apply (Doob.pos_meas t) (h.meas i),
    Measure.restrict_apply (Doob.pos_meas t (h.meas i))]

def classProb (R : Measure (Pinned.Path n)) (t : ℝ) (D : Set (Row n))
    (k : WindingIndex n) :=
  R.real (position t ⁻¹' D ∩ sector (endpoint t) k) / R.real (position t ⁻¹' D)

theorem class_sum (hD : MeasurableSet D) (h : R (position t ⁻¹' D) ≠ 0) :
    HasSum (classProb R t D) 1 := by
  let A (k : WindingIndex n) := position t ⁻¹' D ∩ sector (endpoint t) k
  have ha (k) : MeasurableSet (A k) :=
    (Doob.pos_meas t hD).inter (sector_meas (endpoint_meas t) k)
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => disjoint_left.mp (cells_disjoint hij) hi.2 hj.2
  have he : (⋃ k, A k) = position t ⁻¹' D := by
    ext γ
    exact ⟨fun hγ => by obtain ⟨k,hk⟩ := mem_iUnion.mp hγ;exact hk.1,
      fun hγ => mem_iUnion.mpr ⟨index (endpoint t γ).2,hγ,(mem_cell _ _).mpr rfl⟩⟩
  have H := (measure_iUnion (μ := R) hd ha).symm.trans (congrArg R he)
  have hs := ENNReal.hasSum_toReal (H ▸ measure_ne_top R _ : ∑' k, R (A k) ≠ ∞)
  rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),H] at hs
  have G := hs.div_const (R (position t ⁻¹' D)).toReal
  rw [div_self (ENNReal.toReal_pos h (measure_ne_top _ _)).ne'] at G
  exact G

theorem discrete_limit {α : Type*} {f : ι → α → ℝ} {g : α → ℝ}
    (hf : ∀ i k, 0 ≤ f i k) (hg : ∀ k, 0 ≤ g k)
    (hs : ∀ᶠ i in l, HasSum (f i) 1) (ht : HasSum g 1)
    (hp : ∀ k, Tendsto (fun i => f i k) l (𝓝 (g k))) :
    Tendsto (fun i => ∑' k, |f i k - g k|) l (𝓝 0) := by
  let m (i : ι) (k : α) := min (f i k) (g k)
  have H := tendsto_tsum_of_dominated_convergence (f := m) (g := g) ht.summable
    (fun k => by simpa [m] using (hp k).min (tendsto_const_nhds (x := g k)))
    (Eventually.of_forall fun i k => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hf i k) (hg k))]
      exact min_le_right _ _)
  rw [ht.tsum_eq] at H
  have H' := (tendsto_const_nhds (x := (1:ℝ)+1)).sub (H.const_mul 2)
  rw [show (1:ℝ)+1-2*1 = 0 by norm_num] at H'
  refine H'.congr' ?_
  filter_upwards [hs] with i hi
  have hm : Summable (m i) := Summable.of_nonneg_of_le (fun k => le_min (hf i k) (hg k))
    (fun k => min_le_right _ _) ht.summable
  have hc := (hi.add ht).sub (hm.hasSum.mul_left 2)
  refine hc.tsum_eq.symm.trans (tsum_congr fun k => ?_)
  unfold m
  rcases le_total (f i k) (g k) with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)];ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)];ring


/-- Twice total variation tends to zero, with the sum over the full winding lattice. -/
theorem variation (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (ht : 0 < t) (h : Shrinks l B z) :
    Tendsto (fun i => ∑' k, |classProb R t (B i) k - loopWeight b t (masses z) k|)
      l (𝓝 0) := by
  obtain ⟨hg,hs⟩ := loop_probability hn hb ht hz
  exact discrete_limit (fun _ _ => div_nonneg measureReal_nonneg measureReal_nonneg) hg
    ((eventual_return hn hb p hz ht h).mono fun i hi => class_sum (h.meas i) hi)
    hs (sector_limit hn hb p hz ht h)

end FlagAreas.Return
