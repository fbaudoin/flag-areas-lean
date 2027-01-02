module

public import FlagAreas.Patching.Version

/-! Stopping bounded continuous local martingale increments by bisection.
Only the strict past event τ < t needs to be observed at time t. -/

open Filter Topology MeasureTheory Set
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Patching

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t a b T C : ℝ} {Y : ℝ → Ω → ℂ}
    {τ : Ω → ℝ} {u v : Ω → ℂ}

structure Past (ℱ : Filtration ℝ≥0 m) (τ : Ω → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ τ x
  before : ∀ s, 0 ≤ s → MeasurableSet[ℱ s.toNNReal] {x | τ x < s}

theorem Step.join (h : Step P ℱ a s u) (k : Step P ℱ s b v) (ha : a ≤ s) (hb : s ≤ b) :
    Step P ℱ a b (fun x => u x + v x) := by
  refine ⟨(h.meas.mono (ℱ.mono (Real.toNNReal_mono hb)) le_rfl).add k.meas,h.int.add k.int,?_⟩
  intro E he
  rw [integral_add h.int.restrict k.int.restrict,h.mean E he,
    k.mean E (ℱ.mono (Real.toNNReal_mono ha) _ he),add_zero]

/-- On each path the dyadic approximation takes the first right endpoint
strictly after τ, clipped to the given interval. -/
def cut (a b t : ℝ) : ℕ → ℝ
  | 0 => if t < a then a else b
  | k+1 => if t < (a+b)/2 then cut a ((a+b)/2) t k else cut ((a+b)/2) b t k

theorem cut_left (h : a ≤ b) (ht : t < a) (k : ℕ) : cut a b t k = a := by
  induction k generalizing a b with
  | zero => simp [cut,ht]
  | succ k ih =>
    rw [cut,ite_eq_left (by linarith)]
    exact ih (by linarith) ht

theorem cut_right (h : a ≤ b) (ht : b ≤ t) (k : ℕ) : cut a b t k = b := by
  induction k generalizing a b with
  | zero => simp [cut,not_lt.mpr (h.trans ht)]
  | succ k ih =>
    rw [cut,ite_eq_right (by linarith)]
    exact ih (by linarith) ht

theorem cut_bounds (h : a ≤ b) (t : ℝ) (k : ℕ) :
    cut a b t k ∈ Icc a b ∧
    dist (cut a b t k) (max a (min b t)) ≤ (b-a) * (1/2:ℝ)^k := by
  induction k generalizing a b with
  | zero =>
    simp only [cut,Real.dist_eq,abs_le,pow_zero,mul_one,mem_Icc]
    split_ifs <;> simp only [max_def,min_def] <;> split_ifs <;> constructor <;> constructor <;> linarith
  | succ k ih =>
    rw [cut,pow_succ]
    split_ifs with ht
    · obtain ⟨h₁,h₂⟩ := ih (a := a) (b := (a+b)/2) (by linarith)
      rw [min_eq_right ht.le] at h₂
      rw [min_eq_right (by linarith : t ≤ b)]
      exact ⟨⟨h₁.1,by linarith [h₁.2]⟩,h₂.trans_eq (by ring)⟩
    · obtain ⟨h₁,h₂⟩ := ih (a := (a+b)/2) (b := b) (by linarith)
      rw [max_eq_right (le_min (by linarith) (not_lt.mp ht))] at h₂
      rw [max_eq_right (le_min h (by linarith))]
      exact ⟨⟨by linarith [h₁.1],h₁.2⟩,h₂.trans_eq (by ring)⟩

theorem cut_limit (h : a ≤ b) (t : ℝ) :
    Tendsto (cut a b t) atTop (𝓝[Icc a b] (max a (min b t))) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_iff_dist_tendsto_zero.mpr ?_,
    .of_forall fun k => (cut_bounds h t k).1⟩
  apply squeeze_zero (fun k => dist_nonneg) (fun k => (cut_bounds h t k).2)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (b-a)

theorem Past.cut_step (h : Past ℱ τ)
    (step : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      ∃ v, Step P ℱ a b v ∧ v =ᵐ[P] fun x => Y b x - Y a x)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (k : ℕ) :
    ∃ v, Step P ℱ a b v ∧ v =ᵐ[P] fun x => Y (cut a b (τ x) k) x - Y a x := by
  classical
  induction k generalizing a b with
  | zero =>
    obtain ⟨v,hv,he⟩ := step a b ha hab hb
    refine ⟨_,Step.zero.select hv hab (h.before a ha),?_⟩
    filter_upwards [he] with x hx
    by_cases H : τ x < a <;> simp [cut,H,hx]
  | succ k ih =>
    let c := (a+b)/2
    have h₁ : a ≤ c := by unfold c; linarith
    have h₂ : c ≤ b := by unfold c; linarith
    obtain ⟨v,hv,ev⟩ := ih ha h₁ (h₂.trans hb)
    obtain ⟨w,hw,ew⟩ := ih (ha.trans h₁) h₂ hb
    refine ⟨_,hv.join hw h₁ h₂,?_⟩
    filter_upwards [ev,ew] with x ex ey
    simp only [ex,ey,cut]
    split_ifs with ht
    · rw [cut_left h₂ ht]
      abel
    · rw [cut_right h₁ (not_lt.mp ht)]
      abel

theorem limit_version {u : ℕ → Ω → ℂ} (hm : ∀ i, Measurable (u i)) :
    ∃ v : Ω → ℂ, Measurable v ∧ ∀ ω y, Tendsto (fun i => u i ω) atTop (𝓝 y) → v ω = y := by
  let R (ω : Ω) := limsup (fun i => (u i ω).re) atTop
  let I (ω : Ω) := limsup (fun i => (u i ω).im) atTop
  have hr : Measurable R := Measurable.limsup (fun i => Complex.measurable_re.comp (hm i))
  have hi : Measurable I := Measurable.limsup (fun i => Complex.measurable_im.comp (hm i))
  refine ⟨fun ω => ↑(R ω) + ↑(I ω) * Complex.I, by fun_prop, fun ω y h => ?_⟩
  have H := h
  have he : R ω = y.re := (Complex.continuous_re.continuousAt.tendsto.comp H).limsup_eq
  have he' : I ω = y.im := (Complex.continuous_im.continuousAt.tendsto.comp H).limsup_eq
  simp only [he, he', Complex.re_add_im]

variable [IsProbabilityMeasure P]

theorem Step.of_tendsto {u : ℕ → Ω → ℂ} {Y : Ω → ℂ} (h : ∀ k, Step P ℱ s t (u k))
    (hb : ∀ᵐ ω ∂P, ∀ k, ‖u k ω‖ ≤ C) (hy : ∀ᵐ ω ∂P, Tendsto (fun k => u k ω) atTop (𝓝 (Y ω))) :
    ∃ v, Step P ℱ s t v ∧ v =ᵐ[P] Y := by
  obtain ⟨v, hm, he⟩ := limit_version (m := ℱ t.toNNReal) (fun i => (h i).meas)
  have hv : v =ᵐ[P] Y := hy.mono fun ω hω => he ω _ hω
  have lim : ∀ᵐ ω ∂P, Tendsto (fun k => u k ω) atTop (𝓝 (v ω)) := by
    filter_upwards [hy, hv] with ω hω hω'
    rwa [hω']
  refine ⟨v, ⟨hm, (integrable_const C).mono' (hm.mono (ℱ.le _) le_rfl).aestronglyMeasurable
    ?_, ?_⟩, hv⟩
  · filter_upwards [hb, lim] with ω hω h'
    exact le_of_tendsto h'.norm (Eventually.of_forall hω)
  · intro e he'
    have H := tendsto_integral_of_dominated_convergence (μ := P.restrict e) (fun _ => C)
      (fun i => (h i).int.restrict.aestronglyMeasurable) (integrable_const _)
      (fun k => ae_restrict_of_ae (hb.mono fun ω hω => hω k)) (ae_restrict_of_ae lim)
    exact tendsto_nhds_unique H (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => ((h i).mean e he').symm))

def stopped (τ : Ω → ℝ) (Y : ℝ → Ω → ℂ) (t : ℝ) (x : Ω) := Y (min t (τ x)) x

theorem Past.step (h : Past ℱ τ)
    (step : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      ∃ v, Step P ℱ a b v ∧ v =ᵐ[P] fun x => Y b x - Y a x)
    (bound : ∀ᵐ x ∂P, ∀ t ∈ Icc 0 T, ‖Y t x‖ ≤ C)
    (cont : ∀ᵐ x ∂P, ContinuousOn (fun s => Y s x) (Icc 0 T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∃ v, Step P ℱ a b v ∧ v =ᵐ[P] fun x => stopped τ Y b x - stopped τ Y a x := by
  choose v hv he using h.cut_step step ha hab hb
  refine Step.of_tendsto hv (C := C+C) ?_ ?_
  · filter_upwards [bound,ae_all_iff.mpr he] with x hx ex k
    rw [ex]
    exact (norm_sub_le _ _).trans (add_le_add
      (hx _ (Icc_subset_Icc ha hb (cut_bounds hab (τ x) k).1)) (hx _ ⟨ha,hab.trans hb⟩))
  filter_upwards [cont,ae_all_iff.mpr he] with x hx ex
  simp only [ex,stopped]
  have hm : max a (min b (τ x)) ∈ Icc a b :=
    ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
  have H := ((hx.mono (Icc_subset_Icc ha hb) _ hm).tendsto.comp
    (cut_limit hab (τ x))).sub_const (Y a x)
  rcases le_total a (τ x) with h' | h'
  · rw [max_eq_right (le_min hab h')] at H
    rw [min_eq_left h']
    exact H
  rw [max_eq_left (min_le_of_right_le h')] at H
  rw [min_eq_right (h'.trans hab),min_eq_right h',sub_self]
  rwa [sub_self] at H

end FlagAreas.Patching
