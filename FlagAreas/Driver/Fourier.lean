module

public import FlagAreas.Driver.Discrete

/-! Conditional characteristic functions of compensated two-point sums. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable [IsProbabilityMeasure P]

theorem running_int (p : ContinuousFrame P ℱ U) (hf : ContDiff ℝ 2 f)
    (hs : 0 ≤ s) (ht : 0 ≤ T) (M : Mesh T) (N : ℕ) :
    Integrable (fun x => running (view f) (drift D f) a (shifted U s x) M N (M.size N)) P := by
  have hm := (partial_meas (D := D) p hf hs ht M N (M.size N)).mono (ℱ.le _) le_rfl
  have hc : Continuous wave := by unfold wave; fun_prop
  apply Integrable.const_mul
  exact (integrable_const (1:ℝ)).mono' (hc.measurable.comp hm).aestronglyMeasurable
    (.of_forall fun _ => (wave_norm _).le)

theorem characteristic (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hf : ContDiff ℝ 2 f) (hz : ∀ V : Frame n, f (V,V) = 0)
    (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s.toNNReal] A) (ha : 0 ≤ a)
    (hd : ∀ V : Frame n, (drift D f V V).re = -a) (ht : 0 ≤ T) (M : Mesh T) :
    Tendsto (fun N => ∫ x in A,
      wave (partialSum (view f) (drift D f) (shifted U s x) M N (M.size N)) ∂P)
      atTop (𝓝 (↑(P.real A) * ↑(Real.exp (-a*T)))) := by
  let R (N : ℕ) (x : Ω) := running (view f) (drift D f) a (shifted U s x) M N (M.size N)
  let Z (N : ℕ) (x : Ω) := discrete (view f) (drift D f) a (shifted U s x) M N
  let K := (Real.exp (-a*T) : ℂ)
  have he := ℱ.le _ _ hA
  have hi (N : ℕ) : IntegrableOn (Z N) A P :=
    (integrable_indicator_iff he).mp (discrete_mean p hp hf hz hs hA ha ht M N).1
  have hr (N : ℕ) : IntegrableOn (R N) A P := (running_int p hf hs ht M N).integrableOn
  have h0 (N : ℕ) : (∫ x in A, Z N x ∂P) = 0 := by
    rw [← integral_indicator he]
    exact (discrete_mean p hp hf hz hs hA ha ht M N).2
  have hc : CompactSpace (Frame n) := inferInstance
  obtain ⟨C,hC⟩ := @residual_dom (Frame n) T M (view f) _ a _ hc ha ht hd (drift_cont D hf)
  have H := tendsto_integral_of_dominated_convergence (μ := P.restrict A)
    (F := fun N x => R N x - K - Z N x) (f := fun _ => (0:ℂ)) (fun _ => C)
    (fun N => (((hr N).sub (integrable_const K)).sub (hi N)).aestronglyMeasurable)
    (integrable_const _)
    (fun N => ae_restrict_of_ae ((shift_cont s p).mono fun _ h => hC _ h N))
    (ae_restrict_of_ae ((shift_cont s p).mono fun _ h =>
      @residual_zero (Frame n) T M (view f) _ a _ _ hc ha ht hd (drift_cont D hf) h))
  rw [integral_zero] at H
  have H' := H.add_const (↑(P.real A) * K)
  rw [zero_add] at H'
  refine H'.congr' ?_
  filter_upwards [M.finish] with N hN
  erw [integral_sub ((hr N).sub (integrable_const K)) (hi N),h0,sub_zero,
    integral_sub (hr N) (integrable_const K),setIntegral_const,Complex.real_smul,sub_add_cancel]
  simp [R,running,hN]

theorem characteristic_limit (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hf : ContDiff ℝ 2 f) (hz : ∀ V : Frame n, f (V,V) = 0)
    (hs : 0 ≤ s) (hA : MeasurableSet[ℱ s.toNNReal] A) (ha : 0 ≤ a)
    (hd : ∀ V : Frame n, (drift D f V V).re = -a) (ht : 0 ≤ T) (M : Mesh T)
    {Y : Ω → ℝ} (hy : TendstoInMeasure P (fun N x =>
      partialSum (view f) (drift D f) (shifted U s x) M N (M.size N)) atTop Y) :
    (∫ x in A, wave (Y x) ∂P) = ↑(P.real A) * ↑(Real.exp (-a*T)) := by
  obtain ⟨k,hk,h⟩ := hy.exists_seq_tendsto_ae
  have hc : Continuous wave := by unfold wave; fun_prop
  refine tendsto_nhds_unique ?_ ((characteristic p hp hf hz hs hA ha hd ht M).comp hk.tendsto_atTop)
  exact tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun i => (hc.measurable.comp
      ((partial_meas p hf hs ht M (k i) _).mono (ℱ.le _) le_rfl)).aestronglyMeasurable)
    (integrable_const _) (fun _ => .of_forall fun _ => (wave_norm _).le)
    (ae_restrict_of_ae (h.mono fun _ hx => (hc.tendsto _).comp hx))

end FlagAreas.Driver
