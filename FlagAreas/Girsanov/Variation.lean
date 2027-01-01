module

public import FlagAreas.Girsanov.Weighted
public import FlagAreas.Girsanov.Displace

/-! Transport of Itô sums by a continuous predictable shift. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Girsanov

open Driver Rotate ProbabilityTheory

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {R : ℝ → Ω → Rotate.Vector n} {u : Rotate.Vector n}

variable {K : Coefficients n} {x : Ω}

def expense (K : Coefficients n) (U : ℝ → Ω → Frame n) (c : Rates n)
    (R : ℝ → Ω → Rotate.Vector n) (i j : Fin n) (x : Ω) (v : ℝ) :=
  K i j (U v x) * ((c (i,j):ℝ) * R v x (i,j))

omit m in
theorem cost (i j : Fin n) (hk : ContinuousOn (fun v => K i j (U v x)) (Ici 0))
    (hr : ContinuousOn (fun v => R v x) (Ici 0)) (ht : 0 ≤ T) (M : Mesh T) :
    Tendsto (fun N => ito (K i j) U (B i j) M N x -
      ito (K i j) U (displace c R B i j) M N x) atTop
      (𝓝 (∫ v in (0:ℝ)..T, expense K U c R i j x v)) := by
  have H : ContinuousOn (fun v => (c (i,j):ℝ) * R v x (i,j)) (Ici 0) :=
    continuousOn_const.mul ((continuous_apply _).comp_continuousOn hr)
  apply (weighted_integral hk H ht M).congr
  intro N
  rw [ito,ito,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h₁ := M.nonneg ht N l
  have h₂ := M.nonneg ht N (l+1)
  simp only [displace,primitive_eq hr (continuous_apply (i,j)) h₁,
    primitive_eq hr (continuous_apply (i,j)) h₂,intervalIntegral.integral_const_mul,
    split_integral hr (continuous_apply (i,j)) h₁ (M.step ht N l)]
  ring

omit m in
theorem total (hk : ∀ i j, ContinuousOn (fun v => K i j (U v x)) (Ici 0))
    (hr : ContinuousOn (fun v => R v x) (Ici 0)) (ht : 0 ≤ T) (M : Mesh T) :
    Tendsto (fun N => itoSum K U B M N x - itoSum K U (displace c R B) M N x) atTop
      (𝓝 (∫ v in (0:ℝ)..T, ∑ i, ∑ j, expense K U c R i j x v)) := by
  have hi (i j : Fin n) : IntervalIntegrable (expense K U c R i j x) volume 0 T :=
    integrable_on ((hk i j).mul (continuousOn_const.mul ((continuous_apply _).comp_continuousOn hr))) le_rfl ht
  have hi' (i : Fin n) : IntervalIntegrable
      (fun v => ∑ j, expense K U c R i j x v) volume 0 T := by
    convert IntervalIntegrable.sum Finset.univ (fun j _ => hi i j) using 1
    funext v
    exact (Finset.sum_apply _ _ _).symm
  rw [intervalIntegral.integral_finsetSum (fun i _ => hi' i)]
  simp only [intervalIntegral.integral_finsetSum (fun j _ => hi _ j),itoSum,← Finset.sum_sub_distrib]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => cost i j (hk i j) hr ht M

omit [IsProbabilityMeasure P] in
theorem ito_meas (hb : ∀ i j t, 0 ≤ t → Measurable[ℱ t.toNNReal] (B i j t))
    (hk : ∀ i j t, 0 ≤ t → Measurable (fun x => K i j (U t x)))
    (ht : 0 ≤ T) (M : Mesh T) (N : ℕ) :
    Measurable (itoSum K U B M N) := by
  have H (i j : Fin n) (l : ℕ) := (hb i j _ (M.nonneg ht N l)).mono (ℱ.le _) le_rfl
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    Finset.measurable_fun_sum _ fun l _ =>
      (hk i j _ (M.nonneg ht N l)).mul ((H i j (l+1)).sub (H i j l))

omit [IsProbabilityMeasure P] in
theorem transport {Q : Measure Ω} [IsFiniteMeasure Q] (hq : Q ≪ P)
    (b : Brownian P ℱ B c) (h : Observed ℱ R)
    (hr : ∀ᵐ x ∂P, ContinuousOn (fun v => R v x) (Ici 0))
    (hm : ∀ i j t, 0 ≤ t → Measurable (fun x => K i j (U t x)))
    (hk : ∀ᵐ x ∂P, ∀ i j, ContinuousOn (fun v => K i j (U v x)) (Ici 0))
    (ht : 0 ≤ T) (M : Mesh T) {Z : Ω → ℝ}
    (hz : TendstoInMeasure P (itoSum K U B M) atTop Z) :
    TendstoInMeasure Q (itoSum K U (displace c R B) M) atTop
      (fun x => Z x - ∫ v in (0:ℝ)..T, ∑ i, ∑ j, expense K U c R i j x v) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun N =>
    (ito_meas (fun i j t ht => adapted b h i j ht) hm ht M N).aestronglyMeasurable)).mpr
  intro l hl
  obtain ⟨k,hk',h'⟩ := (hz.comp hl.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨k,hk',hq.ae_le ?_⟩
  filter_upwards [h',hr,hk] with x hx h1 h2
  have hc := (total (c := c) (B := B) h2 h1 ht M).comp (hl.tendsto_atTop.comp hk'.tendsto_atTop)
  simpa only [Function.comp_apply,sub_sub_cancel] using hx.sub hc

end FlagAreas.Girsanov
