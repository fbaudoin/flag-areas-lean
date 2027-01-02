module

public import FlagAreas.Transport.Gauge

/-! Parallel transport calculated from a finite sequence of nested flags. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Transport

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

open PathArea

variable [NeZero n]

def read (w : Paths n) (M : Mesh T) (N k : ℕ) := w (M.time N k).toNNReal

def predict (V : Frame n) (w : Paths n) (M : Mesh T) (N : ℕ) :=
  choose (w T.toNNReal) * phaseMatrix (fun j =>
    travel (read w M N) (M.size N) j * gauge V j)

theorem predict_flag (V : Frame n) (w : Paths n) (M : Mesh T) (N : ℕ) :
    flag (predict V w M N) = w T.toNNReal := by
  rw [predict,Symmetry.flag_phase,flag_choose]

theorem past (V : Frame n) {v w : Paths n} (ht : 0 ≤ T) (M : Mesh T) (N : ℕ)
    (h : ∀ s, s ≤ T.toNNReal → v s = w s) :
    predict V v M N = predict V w M N := by
  have he (k : ℕ) (hk : k ≤ M.size N) : read v M N k = read w M N k :=
    h _ (Real.toNNReal_mono (M.mem ht hk).2)
  rw [predict,predict,h _ le_rfl]
  congr 2
  funext j
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  have h' := Finset.mem_range.mp hk
  rw [he k h'.le,he _ (Nat.succ_le_of_lt h')]


omit [NeZero n] in
theorem link_meas (j : Fin n) : Measurable (fun z : Frame n × Frame n => (link z.1 z.2 j : ℂ)) := by
  have H := (overlap_smooth j).continuous.comp
    ((continuous_subtypeVal.comp (continuous_fst (X := Frame n) (Y := Frame n))).prodMk
      (continuous_subtypeVal.comp continuous_snd))
  exact ((show Continuous (fun z : Circle => (z : ℂ)) from continuous_subtypeVal).comp Circle.exp.continuous).measurable.comp (Complex.measurable_arg.comp H.measurable)

theorem hop_meas (j : Fin n) : Measurable (fun z : FullFlag n × FullFlag n =>
    (hop z.1 z.2 j : ℂ)) :=
  ((link_meas j).comp (((choose_meas n).comp measurable_fst).prodMk
    ((choose_meas n).comp measurable_snd))).inv

theorem travel_meas (M : Mesh T) (N : ℕ) (j : Fin n) :
    Measurable (fun w : Paths n => (travel (read w M N) (M.size N) j : ℂ)) := by
  change Measurable (fun w : Paths n => Circle.coeHom (travel (read w M N) (M.size N) j))
  simp only [travel,read,map_prod]
  apply Finset.measurable_fun_prod
  intro k _
  have E (l : ℕ) : Measurable (fun z : Paths n => z (M.time N l).toNNReal) :=
    measurable_pi_apply _
  have K := (hop_meas j).comp ((E k).prodMk (E (k+1)))
  simp only [Function.comp_def] at K
  exact K

theorem gauge_meas (j : Fin n) : Measurable (fun V : Frame n => (gauge V j : ℂ)) :=
  by
    have H := (link_meas j).comp (((choose_meas n).comp (Normal.flag_measurable n)).prodMk
      (measurable_id (α := Frame n)))
    simpa only [gauge,Function.comp_def,id_eq] using H

theorem predict_phase (M : Mesh T) (N : ℕ) (j : Fin n) :
    Measurable (fun z : Frame n × Paths n =>
      (↑(travel (read z.2 M N) (M.size N) j * gauge z.1 j) : ℂ)) :=
  ((travel_meas M N j).comp measurable_snd).mul ((gauge_meas j).comp measurable_fst)

theorem predict_meas (M : Mesh T) (N : ℕ) :
    Measurable (fun z : Frame n × Paths n => predict z.1 z.2 M N) := by
  have H : Measurable (fun z : Frame n × Paths n => choose (z.2 T.toNNReal)) :=
    (choose_meas n).comp ((measurable_pi_apply T.toNNReal).comp measurable_snd)
  apply (Normal.entry_embedding n).measurable_comp_iff.mp
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  change Measurable (fun z : Frame n × Paths n => predict z.1 z.2 M N i j)
  simp only [predict,rotate_entry]
  exact ((continuous_subtypeVal.matrix_elem i j).measurable.comp H).mul (predict_phase M N j)

omit m [IsProbabilityMeasure P] in
theorem predict_eq (ht : 0 ≤ T) (M : Mesh T) (x : Ω)
    (hp : ContinuousOn (fun s => U s x) (Ici 0)) :
    ∀ᶠ N in atTop, predict (U 0 x) (Affine.flags (projection U) x) M N =
      U T x * phaseMatrix (fun j =>
        Circle.exp (-(meshSum (view (localAngle j)) U M N x))) := by
  filter_upwards [M.finish,eventually_all.mpr
    (fun j => fine _ ht M (hp.mono Icc_subset_Ici_self) j)] with N hN h
  let V (k : ℕ) := U (M.time N k) x
  have he (j : Fin n) : travel (read (Affine.flags (projection U) x) M N) (M.size N) j =
      gauge (U T x) j / gauge (U 0 x) j *
        Circle.exp (-(meshSum (view (localAngle j)) U M N x)) := by
    have H := travel_eq V (M.size N) j (h j)
    have E : read (Affine.flags (projection U) x) M N = flag ∘ V := by
      funext k
      simp only [read,Affine.flags,projection,V,Function.comp_apply,
        Real.coe_toNNReal _ (M.nonneg ht N k)]
    rw [E,H]
    simp only [V,hN,M.start]
    rfl
  have hT : Affine.flags (projection U) x T.toNNReal = flag (U T x) := by
    simp [Affine.flags,projection,Real.coe_toNNReal _ ht]
  rw [predict,hT]
  conv_rhs => lhs; rw [← restore (U T x)]
  rw [mul_assoc,← Symmetry.phase_mul]
  congr 2
  funext j
  rw [he,Pi.mul_apply]
  rw [mul_right_comm,div_mul_cancel]

end FlagAreas.Transport
