module

public import FlagAreas.Lamperti.Series

/-! Passing from the bounded Taylor tests to the Fourier martingales. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Clock
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Lamperti

open FlagAreas.Euclidean
open scoped ComplexConjugate

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}
    {r t s a : ℝ} {z : Row n} {G : Ω → Pinned.Path n}

variable {R C T : ℝ} {w : Ω × Γ} {L : Form n}

def fourier (B : ℝ≥0 → Γ → ℝ) (r : ℝ) (G : Ω → Pinned.Path n) (L : Form n) :=
  corrected (fun s w => wave L (point B r G s w)) (force B r G L (wave L))

theorem poly_cont (N : ℕ) (L : Form n) : Continuous (poly N L) := by
  unfold poly trunc
  fun_prop

theorem wave_cont (L : Form n) : Continuous (wave L) := by
  unfold wave argF
  fun_prop

omit m k in
theorem force_norm (f : Row n → ℂ) :
    ‖force B r G L f s w‖ =
      ‖symbol L‖ * ‖f (point B r G s w)‖ * radius B r (speed n) s w.2 ^ 2 := by
  rw [force,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]

omit m in
theorem force_cont (h : Driver Q B) (r : ℝ) (G : Ω → Pinned.Path n) (w : Ω × Γ)
    (L : Form n) {f : Row n → ℂ} (hf : Continuous f) :
    Continuous (fun s => force B r G L f s w) :=
  (continuous_const.mul (hf.comp (point_cont h r G w))).mul
    (((h.radius_cont _ _ _).pow 2).ofReal)

omit m in
theorem approximation (h : Driver Q B) (ht : 0 ≤ t) (htT : t ≤ T)
    (hr : ∀ s ∈ Icc 0 t, radius B r (speed n) s w.2 ≤ R)
    (hc : 0 ≤ C) (hp : ∀ s ∈ Icc 0 t, ∀ N, ‖poly N L (point B r G s w)‖ ≤ C) :
    (∀ N, ‖approx B r G L N t w‖ ≤ C + ‖symbol L‖ * C * R^2 * T) ∧
    Tendsto (fun N => approx B r G L N t w) atTop (𝓝 (fourier B r G L t w)) := by
  have hb (N : ℕ) (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖force B r G L (poly N L) s w‖ ≤ ‖symbol L‖ * C * R^2 := by
    rw [force_norm]
    have hn : 0 ≤ radius B r (speed n) s w.2 := (exp_pos _).le
    gcongr
    · exact hp s hs N
    exact hr s hs
  constructor
  · intro N
    exact (norm_sub_le _ _).trans (add_le_add (hp _ ⟨ht,le_rfl⟩ _)
      ((integral_bound ht (hb N)).trans (mul_le_mul_of_nonneg_left htT (by positivity))))
  have he := (poly_limit L (point B r G t w)).comp (tendsto_add_atTop_nat 1)
  simp only [approx,corrected,fourier,intervalIntegral.integral_of_le ht]
  refine he.sub (tendsto_integral_of_dominated_convergence (fun _ => ‖symbol L‖ * C * R^2)
    (F := fun N s => force B r G L (poly N L) s w)
    (fun N => (force_cont h r G w L (poly_cont N L)).aestronglyMeasurable)
    (integrable_const _) ?_ ?_)
  · intro N
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hb N s (Ioc_subset_Icc_self hs)
  filter_upwards with s
  exact (tendsto_const_nhds.mul (poly_limit L (point B r G s w))).mul tendsto_const_nhds

theorem MeanZero.gain_limit {F H : ℕ → Ω → ℂ} {f g : Ω → ℂ} {A : Set Ω}
    {D : Ω → ℝ} (hd : Integrable D P)
    (hz : ∀ N, MeanZero P (A.indicator (fun w => F N w - H N w)))
    (hb : ∀ᵐ w ∂P, (∀ N, ‖F N w‖ ≤ D w) ∧ Tendsto (fun N => F N w) atTop (𝓝 (f w)))
    (hc : ∀ᵐ w ∂P, (∀ N, ‖H N w‖ ≤ D w) ∧ Tendsto (fun N => H N w) atTop (𝓝 (g w))) :
    MeanZero P (A.indicator (fun w => f w - g w)) := by
  refine MeanZero.limit hz (D := fun w => D w + D w) (hd.add hd) ?_ ?_
  · intro N
    filter_upwards [hb,hc] with w hw hw'
    by_cases h : w ∈ A
    · rw [indicator_of_mem h]
      exact (norm_sub_le _ _).trans (add_le_add (hw.1 N) (hw'.1 N))
    rw [indicator_of_notMem h,norm_zero]
    have hn := (norm_nonneg _).trans (hw.1 N)
    exact add_nonneg hn hn
  filter_upwards [hb,hc] with w hw hw'
  by_cases h : w ∈ A
  · simp only [indicator_of_mem h]
    exact hw.2.sub hw'.2
  simp only [indicator_of_notMem h]
  exact tendsto_const_nhds

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Row n} {E : Set (Ω × Γ)}

theorem stopped (hn : 2 ≤ n) (p : Round P ℱ X G z) (h : Driver Q B)
    (r : ℝ) (hr : exp (log r) ≤ R) (L : Form n) (hs : 0 ≤ s) (hst : s ≤ t)
    (ha : MeasurableSet[joint ℱ h.obs s.toNNReal] E) :
    MeanZero (P.prod Q) (gain E (capped B r (speed n) t R s) (capped B r (speed n) t R t)
      (fourier B r G L)) := by
  obtain ⟨C,hC,hb⟩ := poly_bound R L
  let D := C + ‖symbol L‖ * C * R^2 * t
  let U := capped (Ω := Ω) B r (speed n) t R
  have ht := hs.trans hst
  have H (u : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) :
      ∀ᵐ w ∂P.prod Q, (∀ N, ‖approx B r G L N (U u w) w‖ ≤ D) ∧
        Tendsto (fun N => approx B r G L N (U u w) w) atTop
          (𝓝 (fourier B r G L (U u w) w)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae p.paths] with w hw
    have hc := h.radius_cont r (speed n) w.2
    have he : radius B r (speed n) 0 w.2 ≤ R := by simpa [radius,h.start] using hr
    have he' (s : ℝ) (hs : s ∈ Icc 0 (U u w)) : radius B r (speed n) s w.2 ≤ R :=
      exit_bound (f := fun u => radius B r (speed n) u w.2) ht hc he ⟨hs.1,hs.2.trans (min_le_right _ _)⟩
    exact approximation h (le_min hu (exit_mem ht hc R).1)
      ((min_le_left _ _).trans hut) he' hC (fun s hs =>
        hb _ ⟨(exp_pos _).le,he' s hs⟩ _ (hw.1.2.1 s).1)
  exact MeanZero.gain_limit (integrable_const D)
    (approx_zero hn p h r R L hs hst ha) (H t ht le_rfl) (H s hs hst)

end FlagAreas.Lamperti
