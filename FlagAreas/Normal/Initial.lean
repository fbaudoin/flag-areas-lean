module

public import FlagAreas.Normal.Uniform

/-! Localizing a logarithmic barrier to an event at time zero. -/

open Filter Topology MeasureTheory Set
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {A : Set Ω} [IsProbabilityMeasure P]
    {F G Y : ℝ → Ω → ℝ} {d x : ℝ}

omit [IsProbabilityMeasure P] in
theorem mask_martingale {M : ℝ≥0 → Ω → ℝ} (h : Martingale M ℱ P)
    (ha : MeasurableSet[ℱ 0] A) : Martingale (fun t => A.indicator (M t)) ℱ P := by
  have H (t : ℝ≥0) : MeasurableSet[ℱ t] A := ℱ.mono bot_le _ ha
  constructor
  · exact fun t => (h.stronglyAdapted t).indicator (H t)
  intro i j hij
  refine (condExp_indicator (h.integrable j) (H i)).trans ?_
  filter_upwards [h.condExp_ae_eq hij] with ω hω
  simp only [indicator,hω]

def center (A : Set Ω) (F : ℝ → Ω → ℝ) (t : ℝ) := A.indicator (F t - F 0)

def mask (A : Set Ω) (G : ℝ → Ω → ℝ) (t : ℝ) := A.indicator (G t)

theorem centered (loc : LocalTest P ℱ F G) (ha : MeasurableSet[ℱ 0] A) :
    LocalTest P ℱ (center A F) (mask A G) := by
  obtain ⟨τ,hτ,M,hm,he⟩ := loc
  have H (k : ℕ) := mask_martingale ((hm k).sub (martingale_const_fun ℱ P
    ((hm k).stronglyAdapted 0) ((hm k).integrable 0))) ha
  refine ⟨τ,hτ,_,H,?_⟩
  filter_upwards [he] with ω hω k t
  by_cases hw : ω ∈ A
  · simp [center,mask,hw,hω,compensated,accumulated]
    ring
  simp [center,mask,hw,compensated,accumulated]

omit m in
theorem mask_major {K b : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ K) (ω : Ω)
    (hinit : ω ∈ A → F 0 ω ≤ K) (hl : ∀ s, 0 ≤ s → -1 ≤ F s ω)
    (hg : ∀ s, 0 ≤ s → G s ω ≤ b) (T : ℝ≥0) (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
    max 0 (center A F s ω) ≤ compensated (center A F) (mask A G) s ω + (1 + K + b * T) := by
  have H (t : ℝ) : mask A G (max t 0) ω ≤ b := by
    by_cases hw : ω ∈ A
    · simpa only [mask,indicator_of_mem hw] using hg _ (le_max_right t 0)
    simp [mask,hw,hb]
  have hi : accumulated (mask A G) s ω ≤ b * T := by
    unfold accumulated
    by_cases h : IntervalIntegrable (fun t => mask A G (max t 0) ω) MeasureTheory.volume 0 s
    · apply (intervalIntegral.integral_mono_on hs.1 h
        (intervalIntegrable_const (c := b)) (fun t _ => H t)).trans
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left hs.2 hb
    rw [intervalIntegral.integral_undef h]
    positivity
  have hf : -1 - K ≤ center A F s ω := by
    by_cases hw : ω ∈ A
    · simpa only [center,indicator_of_mem hw,Pi.sub_apply] using
        sub_le_sub (hl s hs.1) (hinit hw)
    simp only [center,indicator_of_notMem hw]
    linarith
  unfold compensated
  exact max_le (by linarith) (by linarith)

theorem no_hit_on (hd : 0 ≤ d) (hx : 0 < x)
    (ha : MeasurableSet[ℱ 0] A) (init : ∀ ω ∈ A, x ≤ Y 0 ω)
    (paths : ∀ᵐ ω ∂P, ContinuousOn (fun s => Y s ω) (Ici 0) ∧
      ∀ s, 0 ≤ s → Y s ω ∈ Icc (0 : ℝ) 1)
    (tests : ∀ δ : ℝ, 0 < δ → LocalTest P ℱ (fun t ω => barrier δ (Y t ω))
      (fun t ω => radialGenerator d (barrier δ) (Y t ω)))
    (T : ℝ≥0) : P {ω | ω ∈ A ∧ ∃ t ∈ Icc (0 : ℝ) T, Y t ω = 0} = 0 := by
  let S := {ω | ω ∈ A ∧ ∃ t ∈ Icc (0 : ℝ) T, Y t ω = 0}
  let K := max 0 (-Real.log x)
  have hk : 0 ≤ K := le_max_left _ _
  let C := 1 + K + 2 * d * (T : ℝ)
  suffices B : ∀ r : ℝ, 0 ≤ r → r * P.real S ≤ C by
    refine (measureReal_eq_zero_iff (measure_ne_top P S)).mp ?_
    by_contra hne
    have hpos : 0 < P.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    obtain ⟨r, hr⟩ := exists_gt (max 0 (C / P.real S))
    exact (not_lt.mpr (B r (lt_of_le_of_lt (le_max_left _ _) hr).le))
      ((div_lt_iff₀ hpos).mp (lt_of_le_of_lt (le_max_right _ _) hr))
  intro r hr
  let δ := Real.exp (-(r + K + 1))
  have hd' : 0 < δ := Real.exp_pos _
  have he : δ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let F (t : ℝ) (ω : Ω) := barrier δ (Y t ω)
  have hi (ω : Ω) (hw : ω ∈ A) : F 0 ω ≤ K :=
    (neg_le_neg (Real.log_le_log hx ((init ω hw).trans
      (le_add_of_nonneg_left hd'.le)))).trans (le_max_right _ _)
  have H := (centered (tests δ hd') ha).maximal (C := C) (f₀ := 0) hr T
    (.of_forall fun _ => by simp [center]) (by
      filter_upwards [paths] with ω h
      by_cases hw : ω ∈ A
      · simp only [center,indicator_of_mem hw,Pi.sub_apply,barrier]
        exact ((continuousOn_const.add h.1).log
          (fun t ht => (add_pos_of_pos_of_nonneg hd' (h.2 t ht).1).ne')).neg.sub continuousOn_const
      simp only [center,indicator_of_notMem hw]
      exact continuousOn_const) (by
        filter_upwards [paths] with ω h
        apply mask_major (F := F) (b := 2*d) (by positivity) hk ω (hi ω) _ _ T
        · intro s hs
          obtain ⟨h₁,h₂⟩ := h.2 s hs
          unfold F barrier
          linarith [Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg hd' h₁)]
        exact fun s hs => barrier_drift_le hd hd' (h.2 s hs))
  rw [zero_add] at H
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top P _)) hr) H
  rintro ω ⟨hw,t,ht,hz⟩
  refine ⟨t,ht,?_⟩
  change r < center A F t ω
  rw [center,indicator_of_mem hw,Pi.sub_apply]
  have hzero : F t ω = r + K + 1 := by simp [F,barrier,hz,δ]
  linarith [hi ω hw]

theorem positive_persists (hd : 0 ≤ d) (hm : Measurable[ℱ 0] (Y 0))
    (paths : ∀ᵐ ω ∂P, ContinuousOn (fun s => Y s ω) (Ici 0) ∧
      ∀ s, 0 ≤ s → Y s ω ∈ Icc (0 : ℝ) 1)
    (tests : ∀ δ : ℝ, 0 < δ → LocalTest P ℱ (fun t ω => barrier δ (Y t ω))
      (fun t ω => radialGenerator d (barrier δ) (Y t ω))) :
    ∀ᵐ ω ∂P, 0 < Y 0 ω → ∀ t, 0 ≤ t → 0 < Y t ω := by
  let a (k : ℕ) := 1 / ((k:ℝ)+1)
  have H (N k : ℕ) : ∀ᵐ ω ∂P, ¬(a k ≤ Y 0 ω ∧ ∃ t ∈ Icc (0 : ℝ) (N : ℝ≥0),
      Y t ω = 0) := by
    rw [ae_iff]
    simp only [not_not]
    exact no_hit_on hd (show 0 < a k by unfold a; positivity)
      (hm measurableSet_Ici) (fun _ hw => hw) paths tests (N:ℝ≥0)
  filter_upwards [paths,ae_all_iff.mpr (fun N => ae_all_iff.mpr (H N))] with ω h hω hi
  intro t ht
  obtain ⟨N,hN⟩ := exists_nat_ge t
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hi
  exact lt_of_le_of_ne (h.2 t ht).1 fun he =>
    hω N k ⟨hk.le,t,⟨ht,by simpa using hN⟩,he.symm⟩

theorem random_nonexit (hd : 0 ≤ d) (hm : Measurable[ℱ 0] (Y 0))
    (init : ∀ᵐ ω ∂P, 0 < Y 0 ω)
    (paths : ∀ᵐ ω ∂P, ContinuousOn (fun s => Y s ω) (Ici 0) ∧
      ∀ s, 0 ≤ s → Y s ω ∈ Icc (0 : ℝ) 1)
    (tests : ∀ δ : ℝ, 0 < δ → LocalTest P ℱ (fun t ω => barrier δ (Y t ω))
      (fun t ω => radialGenerator d (barrier δ) (Y t ω))) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → 0 < Y t ω := by
  filter_upwards [init,positive_persists hd hm paths tests] with ω hi h
  exact h hi

end FlagAreas.Normal
