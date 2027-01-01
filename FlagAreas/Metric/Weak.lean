module

public import FlagAreas.Metric.Tensor

/-! The weak Laplace–Beltrami identity with the explicit Berger gradient. -/

open Filter Topology MeasureTheory Set Matrix Complex
open FlagAreas.Geometry hiding normalized
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Metric

open FlagAreas.Normal Berger Surface
variable {n : ℕ} {b : ℝ} {f g : Row n → ℂ}

variable {z v w : Row n}

variable {F G : Row n → ℝ}

def extend (F : Row n → ℝ) (z : Row n) : ℂ := F z

theorem extend_smooth (h : ContDiff ℝ 2 F) : ContDiff ℝ 2 (extend F) :=
  Complex.ofRealCLM.contDiff.comp h

theorem derivative (h : ContDiff ℝ 2 F) (z : Row n) :
    fderiv ℝ (extend F) z = complexify (fderiv ℝ F z) :=
  (Complex.ofRealCLM.hasFDerivAt.comp z ((h.differentiable (by norm_num) z).hasFDerivAt)).fderiv

def gradient (b : ℝ) (F : Row n → ℝ) (z : Row n) := sharp b z (fderiv ℝ F z)

def laplacian (b : ℝ) (G : Row n → ℝ) (z : Row n) := (2 * generator b (extend G) z).re

theorem lap_cont (b : ℝ) (h : ContDiff ℝ 2 G) : Continuous (laplacian b G) :=
  Complex.continuous_re.comp (continuous_const.mul (generator_cont b (extend_smooth h)))

theorem gradient_tangent (b : ℝ) (hz : OnSphere z) (F : Row n → ℝ) :
    dot (gradient b F z) z = 0 := sharp_tangent b hz _

theorem gradient_eval (hb : b ≠ 0) (hz : OnSphere z) (hv : dot v z = 0)
    (F : Row n → ℝ) : metric b z (gradient b F z) v = fderiv ℝ F z v :=
  duality hb hz hv _

theorem volume_integrable (hn : 0 < n) {f : Row n → ℂ} (h : Continuous f) :
    Integrable f (normalized n) := by
  let r : Fin n := ⟨0,hn⟩
  rw [← column_law r,integrable_map_measure h.measurable.aestronglyMeasurable
    (column_cont r).measurable.aemeasurable]
  exact Normal.integrable (h.comp (column_cont r))

theorem volume_sphere (hn : 0 < n) : ∀ᵐ z ∂normalized n, OnSphere z := by
  let r : Fin n := ⟨0,hn⟩
  rw [← column_law r]
  apply (ae_map_iff (column_cont r).measurable.aemeasurable
    sphere_compact.isClosed.measurableSet).mpr
  exact .of_forall fun U => weights_sum (flipFrame U) r

theorem weak (hn : 0 < n) (hb : b ≠ 0) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) :
    (∫ z, F z * laplacian b G z ∂normalized n) =
      -(∫ z, metric b z (gradient b G z) (gradient b F z) ∂normalized n) := by
  have hf := extend_smooth hF
  have hg := extend_smooth hG
  have H := congrArg Complex.re (green hn b hf hg)
  have hc : Continuous (fun z => extend F z * (2 * generator b (extend G) z)) :=
    hf.continuous.mul (continuous_const.mul (generator_cont b hg))
  rw [neg_re,← RCLike.re_to_complex,← integral_re (volume_integrable hn hc),
    ← RCLike.re_to_complex,← integral_re (volume_integrable hn (energy_cont b hf hg))] at H
  refine Eq.trans ?_ (H.trans ?_)
  · apply integral_congr_ae
    filter_upwards with z
    rw [RCLike.re_to_complex,show extend F z = ↑(F z) from rfl,Complex.re_ofReal_mul]
    rfl
  congr 1
  apply integral_congr_ae
  filter_upwards [volume_sphere hn] with z hz
  rw [RCLike.re_to_complex,energy,derivative hF,derivative hG,inverse_metric hb hz,ofReal_re]
  rfl


def Weak (b : ℝ) (G L : Row n → ℝ) : Prop :=
  Continuous L ∧ ∀ F : Row n → ℝ, ContDiff ℝ 2 F →
    (∫ z, F z * L z ∂normalized n) =
      -(∫ z, metric b z (gradient b G z) (gradient b F z) ∂normalized n)

theorem separate (hn : 0 < n) {d : Row n → ℝ} (hd : Continuous d)
    (h : ∀ F : Row n → ℝ, ContDiff ℝ 2 F → (∫ z, F z * d z ∂normalized n) = 0)
    (hz : OnSphere z) : d z = 0 := by
  by_contra h0
  have hp : 0 < d z * d z := mul_self_pos.mpr h0
  have hc : Continuous (fun v => d z * d v) := continuous_const.mul hd
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.eventually (lt_mem_nhds hp))
  let a : ContDiffBump z := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let F (v : Row n) := a v * d z
  have hF : ContDiff ℝ 2 F := a.contDiff.mul contDiff_const
  have hK : Continuous (fun v => F v * d v) := hF.continuous.mul hd
  let r : Fin n := ⟨0,hn⟩
  obtain ⟨U,hU⟩ := completion r hz
  let k (V : Frame n) := F (column r V) * d (column r V)
  have hk : Continuous k := hK.comp (column_cont r)
  have hnn : 0 ≤ k := by
    intro V
    change 0 ≤ a (column r V) * d z * d (column r V)
    rw [mul_assoc]
    by_cases hw : dist (column r V) z < δ
    · exact mul_nonneg a.nonneg (show 0 < d z * d (column r V) from he hw).le
    rw [a.zero_of_le_dist (le_of_not_gt hw),zero_mul]
  have hu : k (flipFrame U) ≠ 0 := by
    change a (U r) * d z * d (U r) ≠ 0
    rw [hU,a.eventuallyEq_one.self_of_nhds,Pi.one_apply,one_mul]
    exact hp.ne'
  have H := h F hF
  rw [← column_law r,integral_map (column_cont r).measurable.aemeasurable
    hK.measurable.aestronglyMeasurable] at H
  exact (integral_pos_of_integrable_nonneg_ne_zero hk (Normal.integrable hk) hnn hu).ne' H

theorem unique (hn : 0 < n) (hb : b ≠ 0) (hG : ContDiff ℝ 2 G)
    {L : Row n → ℝ} (h : Weak b G L) (hz : OnSphere z) :
    L z = laplacian b G z := by
  apply sub_eq_zero.mp
  apply separate hn (h.1.sub (lap_cont b hG)) _ hz
  intro F hF
  have hi {k : Row n → ℝ} (hk : Continuous k) : Integrable (fun z => F z * k z) (normalized n) := by
    let r : Fin n := ⟨0,hn⟩
    have hc : Continuous (fun z => F z * k z) := hF.continuous.mul hk
    rw [← column_law r,integrable_map_measure hc.measurable.aestronglyMeasurable
      (column_cont r).measurable.aemeasurable]
    exact Normal.integrable (hc.comp (column_cont r))
  simp only [Pi.sub_apply,mul_sub]
  rw [integral_sub (hi h.1) (hi (lap_cont b hG)),h.2 F hF,weak hn hb hF hG,sub_self]

end FlagAreas.Metric
