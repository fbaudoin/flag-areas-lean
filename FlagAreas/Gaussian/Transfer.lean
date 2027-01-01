module

public import FlagAreas.Gaussian.Pass

/-! Adding one increment to a conditional Fourier identity. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching FlagAreas.Geometry FlagAreas.Endpoint
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {Z W : ℝ → Ω → ℂ} {f g : Ω → ℂ} {u : Coord n} {b : ℝ} {k : Index n}
    {E : Set Ω} {S T : ℝ≥0}

variable [IsProbabilityMeasure P]

theorem initial_match (p : Tests P ℱ Y W u b)
    (hf : Measurable[ℱ S] f) (hb : ∀ᵐ ω ∂P, ‖f ω‖ ≤ 1)
    (hw : Measurable[history Y S] (W S))
    (hz : ∀ ω, Z S ω ≠ 0) (he : P[f | history Y S] =ᵐ[P] g)
    (E : Set Ω) (hE : MeasurableSet[history Y S] E) :
    Match P Y (scale (fun x => f x * W S x / Z S x) Z) (scale g W) u E S := by
  intro k
  have H : Measurable (fun y => mixed u k y 0) := by unfold mixed mode; fun_prop
  have hl := (history_le p.radial S).trans (ℱ.le S)
  have hL : Measurable[history Y S] (basis u Y W k S) :=
    hw.mul (H.comp (past_meas Y S.val_nonneg le_rfl))
  have hi : Integrable f P := (integrable_const (1:ℝ)).mono'
    (hf.mono (ℱ.le _) le_rfl).aestronglyMeasurable hb
  have hf' : Measurable[ℱ (S:ℝ).toNNReal] f := by rwa [Real.toNNReal_coe]
  have hj := past_integrable hf' hb (p.integrable u k S.val_nonneg)
  have hc := condExp_bilin_of_stronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ)
    hL.stronglyMeasurable (f := f) hj hi
  have h0 : basis u Y (scale (fun x => f x * W S x / Z S x) Z) k S =
      fun x => f x * basis u Y W k S x := by
    funext x
    simp [basis,scale,div_mul_cancel₀ _ (hz x),mul_assoc]
  unfold momentOn
  rw [h0]
  dsimp only
  refine (setIntegral_condExp hl hj hE).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hc,ae_restrict_of_ae he] with x hx hx'
  refine hx.trans ?_
  change P[f | history Y S] x * basis u Y W k S x = _
  rw [hx']
  simp [basis,scale,mul_assoc]

theorem transfer (q : Tests P ℱ Y Z u b) (p : Tests P ℱ Y W u b)
    (hy : ∀ t, 0 ≤ t → ∀ᵐ x ∂P, Simplex (Y t x))
    (hf : Measurable[ℱ S] f) (hb : ∀ᵐ ω ∂P, ‖f ω‖ ≤ 1)
    (hg : Measurable[history Y S] g) (hc : ∀ᵐ ω ∂P, ‖g ω‖ ≤ 1)
    (hw : ∀ R : ℝ≥0, Measurable[history Y R] (W R)) (hn : ∀ ω, W S ω ≠ 0)
    (hz : ∀ ω, ‖Z S ω‖ = 1) (he : P[f | history Y S] =ᵐ[P] g) (hst : S ≤ T) :
    P[fun x => f x * (Z T x / Z S x) | history Y T] =ᵐ[P]
      fun x => g x * (W T x / W S x) := by
  have hz' (x : Ω) : Z S x ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hm (R : ℝ≥0) : Measurable[ℱ R] (Z R) := by
    have H := q.obs R R.val_nonneg
    rwa [Real.toNNReal_coe] at H
  have ha := (hw S).mono (history_le q.radial S) le_rfl
  have q' := q.after ((hf.mul ha).div (hm S)) (by
    filter_upwards [hb,p.paths] with x h h'
    rw [Pi.div_apply,Pi.mul_apply,norm_div,hz,div_one,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (h'.2.2 S S.val_nonneg).1)
  have p' := p.after (hg.mono (history_le q.radial S) le_rfl) hc
  have H := remove_weight_at q'.toPaths p'.toPaths
    (fun _ hE => q'.past p' hy (initial_match p hf hb (hw S) hz' he) hst hE)
    ((hg.mono (history_mono Y hst) le_rfl).mul (hw T))
  let v (x : Ω) := f x * (Z T x / Z S x)
  have hi : Integrable v P := by
    apply (integrable_const (1:ℝ)).mono'
      (((hf.mono (ℱ.le _) le_rfl).mul (((hm T).mono (ℱ.le _) le_rfl).div
        ((hm S).mono (ℱ.le _) le_rfl))).aestronglyMeasurable)
    filter_upwards [hb,q.paths] with x h h'
    change ‖f x * (Z T x / Z S x)‖ ≤ _
    rw [norm_mul,norm_div,hz,div_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (h'.2.2 T T.val_nonneg).1
  have hj : Integrable (fun x => v x * W S x) P := by
    have hm' : Measurable[ℱ (S:ℝ).toNNReal] (W S) := by rwa [Real.toNNReal_coe]
    simpa only [mul_comm] using past_integrable hm'
      (p.paths.mono fun _ h => (h.2.2 S S.val_nonneg).1) hi
  have hh := condExp_bilin_of_stronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ)
    ((hw S).mono (history_mono Y hst) le_rfl).stronglyMeasurable (f := v) hj hi
  have h0 : scale (f * W S / Z S) Z T = fun x => v x * W S x := by
    funext x
    simp only [scale,v,Pi.div_apply,Pi.mul_apply]
    ring
  rw [h0] at H
  filter_upwards [hh.symm.trans H] with x hx
  change P[v | history Y T] x * W S x = g x * W T x at hx
  rw [← mul_div_assoc,← hx,mul_div_cancel_right₀ _ (hn x)]

end FlagAreas.Gaussian
