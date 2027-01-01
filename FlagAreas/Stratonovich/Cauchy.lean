module

public import FlagAreas.Stratonovich.Energy

/-! Pairing an error of vanishing quadratic variation with a finite-energy array. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Stratonovich

open Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

theorem cauchy (l : ℕ → ℕ) {F G : ℕ → Ω → ℕ → ℝ} {Y : Ω → ℝ}
    (hf : ∀ i j, Measurable (fun x => F i x j))
    (hg : ∀ i j, Measurable (fun x => G i x j))
    (h : TendstoInMeasure P (fun N x => energy (F N x) (l N)) atTop (fun _ => 0))
    (k : TendstoInMeasure P (fun N x => energy (G N x) (l N)) atTop Y) :
    TendstoInMeasure P (fun N x => ∑ j ∈ Finset.range (l N), F N x j * G N x j)
      atTop (fun _ => 0) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun N =>
    (Finset.measurable_fun_sum _ fun j _ => (hf N j).mul (hg N j)).aestronglyMeasurable)).mpr
  intro b hb
  obtain ⟨d,hd,h₁⟩ := (h.comp hb.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨e,he,h₂⟩ := (k.comp (hb.comp hd).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨d ∘ e,hd.comp he,?_⟩
  filter_upwards [h₁,h₂] with x hx hy
  have H := (hx.comp he.tendsto_atTop).mul hy
  rw [zero_mul] at H
  have K := squeeze_zero (fun i => sq_nonneg _)
    (fun i => Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (l (b (d (e i)))))
      (F (b (d (e i))) x) (G (b (d (e i))) x)) H
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_apply,Pi.mul_apply,Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs,sub_zero] using K.sqrt

variable {X : ℝ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem error_meas (h : Integral P ℱ U f X) (hf : ContDiff ℝ 2 f)
    (p : ContinuousFrame P ℱ U) (ht : 0 ≤ T) (M : Mesh T) (N i : ℕ) :
    Measurable (fun x => error f U X M N x i) := by
  have hu (j : ℕ) := (frame_observed p _ (M.nonneg ht N j)).mono (ℱ.le _)
  have hx (j : ℕ) := (h.1 _ (M.nonneg ht N j)).mono (ℱ.le _) le_rfl
  exact ((view_cont hf).comp_stronglyMeasurable ((hu i).prodMk (hu (i+1)))).measurable.sub
    ((hx (i+1)).sub (hx i))

def sample (g : Mat n × Mat n → ℝ) (U : ℝ → Ω → Frame n)
    (M : Mesh T) (N : ℕ) (x : Ω) (i : ℕ) :=
  view g (U (M.time N i) x) (U (M.time N (i+1)) x)

variable {g : Mat n × Mat n → ℝ}

omit [IsProbabilityMeasure P] in
theorem sample_meas (hg : ContDiff ℝ 2 g) (p : ContinuousFrame P ℱ U)
    (ht : 0 ≤ T) (M : Mesh T) (N i : ℕ) :
    Measurable (fun x => sample g U M N x i) := by
  have hu (j : ℕ) := (frame_observed p _ (M.nonneg ht N j)).mono (ℱ.le _)
  exact ((view_cont hg).comp_stronglyMeasurable ((hu i).prodMk (hu (i+1)))).measurable

theorem mix (h : Integral P ℱ U f X) (hf : ContDiff ℝ 2 f)
    (hz : ∀ V : Frame n, f (V,V) = 0)
    (hg : ContDiff ℝ 2 g) (hg0 : ∀ V : Frame n, g (V,V) = 0)
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (fun N x => ∑ j ∈ Finset.range (M.size N),
      error f U X M N x j * sample g U M N x j) atTop (fun _ => 0) := by
  obtain ⟨Z,hZ⟩ := integral_exists p hp (hg.pow 2) (fun V => by simp [hg0])
  exact cauchy M.size (error_meas h hf p ht M) (sample_meas hg p ht M)
    (accuracy h hf hz p hp ht M) (hZ.2 T ht M)


def bracket (X Y : ℝ → Ω → ℝ) (M : Mesh T) (N : ℕ) (x : Ω) :=
  ∑ j ∈ Finset.range (M.size N),
    (X (M.time N (j+1)) x - X (M.time N j) x) * (Y (M.time N (j+1)) x - Y (M.time N j) x)

theorem bracket_close {Y : ℝ → Ω → ℝ} (h : Integral P ℱ U f X) (k : Integral P ℱ U g Y)
    (hf : ContDiff ℝ 2 f) (hz : ∀ V : Frame n, f (V,V) = 0)
    (hg : ContDiff ℝ 2 g) (hg0 : ∀ V : Frame n, g (V,V) = 0)
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (ht : 0 ≤ T) (M : Mesh T) :
    Close P (bracket X Y M) (meshSum (view (fun z => f z * g z)) U M) := by
  have E := cauchy M.size (error_meas h hf p ht M) (error_meas k hg p ht M)
    (accuracy h hf hz p hp ht M) (accuracy k hg hg0 p hp ht M)
  have H := Driver.sub (Driver.sub E (mix h hf hz hg hg0 p hp ht M))
    (mix k hg hg0 hf hz p hp ht M)
  simp only [sub_zero] at H
  apply close_diff.mpr
  apply H.congr_left
  intro N
  filter_upwards with x
  simp only [bracket,meshSum,increments,← Finset.sum_sub_distrib,error,sample,view]
  exact Finset.sum_congr rfl fun _ _ => by ring

end FlagAreas.Stratonovich
