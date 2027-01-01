module

public import FlagAreas.Lamperti.Integrable

/-! Martingale identities for the independent radial and spherical components. -/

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

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem extend {f g : Ω × Γ → ℂ} (ℱ : Filtration ℝ≥0 m) (hmB : ∀ t, Measurable (B t)) (s : ℝ≥0)
    (hf : Integrable f (P.prod Q)) (hg : Integrable g (P.prod Q))
    (he : ∀ U V, MeasurableSet[(ℱ s)] U → MeasurableSet[(past B s)] V →
      (∫ w in U ×ˢ V, f w ∂P.prod Q) = ∫ w in U ×ˢ V, g w ∂P.prod Q)
    {A : Set (Ω × Γ)} (ha : MeasurableSet[(ℱ s).prod (past B s)] A) :
    (∫ w in A, f w ∂P.prod Q) = ∫ w in A, g w ∂P.prod Q := by
  have hall : ∫ w, f w ∂P.prod Q = ∫ w, g w ∂P.prod Q := by
    have h₁ : MeasurableSet[(ℱ s)] univ := by let _ := (ℱ s);exact MeasurableSet.univ
    have h₂ : MeasurableSet[(past B s)] univ := by let _ := (past B s);exact MeasurableSet.univ
    simpa using he univ univ h₁ h₂
  have hle := MeasurableSpace.prod_mono (ℱ.le s) (past_le hmB s)
  refine MeasurableSpace.induction_on_inter (m := (ℱ s).prod (past B s))
    (C := fun E _ => (∫ w in E, f w ∂P.prod Q) = ∫ w in E, g w ∂P.prod Q)
    (@generateFrom_prod Ω Γ (ℱ s) (past B s)).symm (@isPiSystem_prod Ω Γ (ℱ s) (past B s)) ?_ ?_ ?_ ?_ A ha
  · simp
  · rintro _ ⟨U,hU,V,hV,rfl⟩
    exact he U V hU hV
  · intro E hE ih
    rw [setIntegral_compl (hle _ hE) hf,setIntegral_compl (hle _ hE) hg,hall,ih]
  intro F hd hF ih
  rw [integral_iUnion (fun i => hle _ (hF i)) hd hf.integrableOn,
    integral_iUnion (fun i => hle _ (hF i)) hd hg.integrableOn]
  exact tsum_congr ih

structure Fair (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (M : ℝ → Ω → ℂ) : Prop where
  cont : ∀ ω, Continuous (fun t => M t ω)
  int : ∀ t, 0 ≤ t → Integrable (M t) P
  event : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ {A}, MeasurableSet[ℱ s.toNNReal] A →
    (∫ w in A, M t w ∂P) = ∫ w in A, M s w ∂P

def corrected (F D : ℝ → Ω → ℂ) (t : ℝ) (w : Ω) :=
  F t w - ∫ u in (0:ℝ)..t, D u w

theorem corrected_int {F D : ℝ → Ω → ℂ} (ht : 0 ≤ t)
    (hf : Integrable (F t) P)
    (hd : Integrable (Function.uncurry D) ((volume.restrict (Ioc 0 t)).prod P)) :
    Integrable (corrected F D t) P := by
  unfold corrected
  simp only [intervalIntegral.integral_of_le ht]
  exact hf.sub hd.integral_prod_right

theorem corrected_event {F D : ℝ → Ω → ℂ} (ht : 0 ≤ t)
    (hf : Integrable (F t) P)
    (hd : Integrable (Function.uncurry D) ((volume.restrict (Ioc 0 t)).prod P))
    (A : Set Ω) :
    ∫ w in A, corrected F D t w ∂P =
      (∫ w in A, F t w ∂P) - ∫ u in (0:ℝ)..t, ∫ w in A, D u w ∂P := by
  simp only [corrected,intervalIntegral.integral_of_le ht]
  erw [integral_sub hf.restrict hd.integral_prod_right.restrict,
    integral_integral_swap (f := D) (hd.mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := A))))]
  rfl

omit m in
theorem corrected_cont {F D : ℝ → Ω → ℂ} {w : Ω}
    (hf : Continuous (fun t => F t w)) (hd : Continuous (fun t => D t w)) :
    Continuous (fun t => corrected F D t w) := by
  refine hf.sub (continuous_iff_continuousAt.mpr fun t => ?_)
  exact (intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable _ _)
    (hd.stronglyMeasurableAtFilter _ _) hd.continuousAt).continuousAt

theorem fair (p : Round P ℱ X G z) (h : Driver Q B) (r : ℝ) (L : Form n) (i j : ℕ) :
    Fair (P.prod Q) (joint ℱ h.obs) (corrected (value B r G L i j) (drift B r G L i j)) := by
  let D := drift B r G L i j
  have hi (t : ℝ) (ht : 0 ≤ t) := corrected_int ht (value_int p h r L i j t)
    (drift_int p h r L i j ht)
  refine ⟨fun w => corrected_cont ((test_smooth L i j).continuous.comp
    (point_cont h r G w)) (drift_cont h r G L i j w),hi,?_⟩
  intro s t hs ht A ha
  have ht' := hs.trans ht
  refine extend ℱ h.obs _ (hi _ ht') (hi _ hs) ?_ ha
  intro U V hu hv
  let J (u : ℝ) := ∫ w in U ×ˢ V, D u w ∂P.prod Q
  have hj : IntervalIntegrable J volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht']
    exact ((drift_int p h r L i j ht').mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := U ×ˢ V)))).integral_prod_left
  have he : (∫ u in (0:ℝ)..s, J u) + (∫ u in s..t, J u) = ∫ u in (0:ℝ)..t, J u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hj.mono_set (by rw [uIcc_of_le hs,uIcc_of_le ht']; exact Icc_subset_Icc_right ht))
      (hj.mono_set (by rw [uIcc_of_le ht,uIcc_of_le ht']; exact Icc_subset_Icc_left hs))
  rw [corrected_event ht' (value_int p h _ _ _ _ _) (drift_int p h _ _ _ _ ht'),
    corrected_event hs (value_int p h _ _ _ _ _) (drift_int p h _ _ _ _ hs)]
  unfold J D at he
  rw [← he,rectangular p h r L i j hs ht hu hv]
  abel

end FlagAreas.Lamperti
