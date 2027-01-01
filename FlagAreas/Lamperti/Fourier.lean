module

public import FlagAreas.Lamperti.Approx

/-! Removing the radial cutoff by uniform integrability on compact time intervals. -/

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

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Row n} {U : Set Ω} {V : Set Γ}
    {L : Form n} {i j : ℕ}

omit [IsProbabilityMeasure Q] in
theorem fourier_meas (h : Driver Q B) (hg : Measurable G) (r : ℝ) (L : Form n)
    (ht : 0 ≤ t) : Measurable (fourier B r G L t) := by
  have hm (s : ℝ) : Measurable (fun w => wave L (point B r G s w)) :=
    (wave_cont L).measurable.comp (point_meas h r hg s)
  have hd : Measurable (Function.uncurry (force B r G L (wave L))) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun w => force_cont h r G w L (wave_cont L)) (fun s =>
        (measurable_const.mul (hm s)).mul
          (((radius_obs h r (speed n) s).comp measurable_snd).pow_const 2).complex_ofReal)
  unfold fourier corrected
  simp only [intervalIntegral.integral_of_le ht]
  exact (hm t).sub hd.stronglyMeasurable.integral_prod_left'.measurable

theorem fourier_dominated (hn : 2 ≤ n) (h : Driver Q B) (r : ℝ) (G : Ω → Pinned.Path n)
    (L : Form n) : Dominated (P.prod Q) (fourier B r G L) := by
  apply Dominated.corrected
  · intro T _
    exact ⟨_,integrable_const 1,.of_forall fun w s _ => (wave_norm L _).le⟩
  intro T ht
  obtain ⟨D,hD,H⟩ := radial_envelope h r (speed_pos hn) 2 ht
  refine ⟨_,(hD.comp_snd P).const_mul ‖symbol L‖,?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae H] with w hw s hs
  rw [force_norm,wave_norm,mul_one]
  exact mul_le_mul_of_nonneg_left (hw s hs) (norm_nonneg _)

theorem fourier_fair (hn : 2 ≤ n) (p : Round P ℱ X G z) (h : Driver Q B) (r : ℝ) (L : Form n) :
    Fair (P.prod Q) (joint ℱ h.obs) (fourier B r G L) := by
  let M := fourier B r G L
  have hd := fourier_dominated (P := P) hn h r G L
  have hi (t : ℝ) (ht : 0 ≤ t) : Integrable (M t) (P.prod Q) := by
    obtain ⟨D,hD,H⟩ := hd t ht
    exact hD.mono' (fourier_meas h p.meas r L ht).aestronglyMeasurable
      (H.mono fun w hw => hw t ⟨ht,le_rfl⟩)
  refine ⟨fun w => corrected_cont ((wave_cont L).comp (point_cont h r G w))
    (force_cont h r G w L (wave_cont L)),hi,?_⟩
  intro s t hs hst E ha
  have ht := hs.trans hst
  obtain ⟨D,hD,H⟩ := hd t ht
  let R (N : ℕ) := exp (log r) + N
  let U (N : ℕ) := capped (Ω := Ω) B r (speed n) t (R N)
  have hb (u : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) :
      ∀ᵐ w ∂P.prod Q, (∀ N, ‖M (U N u w) w‖ ≤ D w) ∧
        Tendsto (fun N => M (U N u w) w) atTop (𝓝 (M u w)) := by
    filter_upwards [H] with w hw
    have hc := h.radius_cont r (speed n) w.2
    refine ⟨fun N => hw _ ⟨le_min hu (exit_mem ht hc (R N)).1,
      (min_le_left _ _).trans hut⟩,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [exit_limit ht hc (exp (log r))] with N hN
    simp only [U,capped,stop,R,hN,min_eq_left hut]
  have hz (N : ℕ) := stopped hn p h r (show exp (log r) ≤ R N from
    le_add_of_nonneg_right (by positivity)) L hs hst ha
  have he := (MeanZero.gain_limit hD hz (hb t ht le_rfl) (hb s hs hst)).2
  rw [integral_indicator ((joint ℱ h.obs).le _ _ ha),
    integral_sub (hi _ ht).restrict (hi _ hs).restrict] at he
  exact sub_eq_zero.mp he

end FlagAreas.Lamperti
