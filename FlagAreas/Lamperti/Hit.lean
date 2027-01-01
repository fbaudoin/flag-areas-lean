module

public import FlagAreas.Lamperti.Bound

/-! Stopping the angular-time process when its radius reaches a prescribed level. -/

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

variable {T R : ℝ} {f : ℝ → ℝ}

def exit (T R : ℝ) (f : ℝ → ℝ) := sInf {u | 0 ≤ u ∧ (T ≤ u ∨ R ≤ f u)}

theorem exit_le (ht : 0 ≤ T) (R : ℝ) (f : ℝ → ℝ) : exit T R f ≤ T :=
  csInf_le ⟨0,fun _ hu => hu.1⟩ ⟨ht,Or.inl le_rfl⟩

theorem exit_mem (ht : 0 ≤ T) (hf : Continuous f) (R : ℝ) :
    0 ≤ exit T R f ∧ (T ≤ exit T R f ∨ R ≤ f (exit T R f)) := by
  have hc : IsClosed {u | 0 ≤ u ∧ (T ≤ u ∨ R ≤ f u)} :=
    isClosed_Ici.inter (isClosed_Ici.union (isClosed_le continuous_const hf))
  exact hc.csInf_mem ⟨T,ht,Or.inl le_rfl⟩ ⟨0,fun _ hu => hu.1⟩

theorem before (ht : 0 ≤ T) (hf : Continuous f) (_hs : 0 ≤ s) (hst : s < T) :
    s < exit T R f ↔ MapsTo f (Icc 0 s) (Iio R) := by
  constructor
  · intro h u hu
    exact lt_of_not_ge fun H => h.not_ge ((csInf_le
      (s := {v | 0 ≤ v ∧ (T ≤ v ∨ R ≤ f v)}) ⟨0,fun _ hv => hv.1⟩
      (show u ∈ _ from ⟨hu.1,Or.inr H⟩)).trans hu.2)
  intro h
  by_contra! hle
  obtain ⟨hn,he⟩ := exit_mem ht hf R
  exact (h ⟨hn,hle⟩ : f (exit T R f) < R).not_ge (he.resolve_left (hle.trans_lt hst).not_ge)

theorem exit_bound (ht : 0 ≤ T) (hf : Continuous f) (hr : f 0 ≤ R)
    (hs : s ∈ Icc 0 (exit T R f)) : f s ≤ R := by
  by_contra! H
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hs.1 hf.continuousOn
    (show R ∈ Icc (f 0) (f s) from ⟨hr,H.le⟩)
  have hlt : u < s := hu.2.lt_of_ne (by rintro rfl;exact H.ne he.symm)
  exact ((before ht hf hu.1 (hlt.trans_le (hs.2.trans (exit_le ht R f)))).mp
    (hlt.trans_le hs.2) ⟨hu.1,le_rfl⟩ : f u < R).ne he

theorem exit_limit (ht : 0 ≤ T) (hf : Continuous f) (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, exit T (c + N) f = T := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hf.continuousOn
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (D-c))] with N hN
  have he := exit_le ht (c+N) f
  obtain ⟨hn,H⟩ := exit_mem ht hf (c+N)
  refine he.antisymm (H.resolve_right ?_)
  have := (Real.le_norm_self _).trans (hD _ ⟨hn,he⟩)
  linarith

def stop (B : ℝ≥0 → Γ → ℝ) (r a T R : ℝ) (y : Γ) :=
  exit T R (fun u => radius B r a u y)

theorem stop_past (h : Driver Q B) (r a R : ℝ) (ht : 0 ≤ T) (hs : 0 ≤ s) :
    MeasurableSet[past B s.toNNReal] {y | s < stop B r a T R y} := by
  have hc := h.radius_cont r a
  let _ := past B s.toNNReal
  rcases lt_or_ge s T with hst|hst
  · let F (y : Γ) : C(ℝ,ℝ) := ⟨fun u => radius B r a (min u s) y,
      (hc y).comp (continuous_id.min continuous_const)⟩
    have hm : Measurable F := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro u
      have hb : Measurable (B (min u s).toNNReal) :=
        (past_obs B _).mono (past_mono B (Real.toNNReal_mono (min_le_right u s))) le_rfl
      exact continuous_exp.measurable.comp ((measurable_const.add hb).add measurable_const)
    have he : {y | s < stop B r a T R y} =
        F ⁻¹' {g : C(ℝ,ℝ) | MapsTo g (Icc 0 s) (Iio R)} := by
      ext y
      simp only [mem_ofPred_eq,stop,before ht (hc y) hs hst,mem_preimage]
      exact ⟨fun H {u} hu => by simpa [F,min_eq_left hu.2] using H hu,
        fun H {u} hu => by simpa [F,min_eq_left hu.2] using H hu⟩
    rw [he]
    exact hm (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Iio).measurableSet
  have he : {y | s < stop B r a T R y} = ∅ :=
    eq_empty_of_forall_notMem fun y hy => (exit_le ht R (fun u => radius B r a u y)).trans hst |>.not_gt hy
  rw [he]
  exact MeasurableSet.empty

theorem stop_active (h : Driver Q B) {ℱ : Filtration ℝ≥0 m} (r a R : ℝ)
    (ht : 0 ≤ T) {A : Set (Ω × Γ)} (ha : MeasurableSet[joint ℱ h.obs s.toNNReal] A) :
    Active (P.prod Q) (joint ℱ h.obs) A (fun w => min s (stop B r a T R w.2))
      (fun w => min t (stop B r a T R w.2)) := by
  intro u hu
  let 𝒢 := joint ℱ h.obs
  by_cases H : s ≤ u ∧ u < t
  · refine ⟨A ∩ Prod.snd ⁻¹' {y | u < stop B r a T R y},?_,.of_forall fun w => ?_⟩
    · have hA := 𝒢.mono (Real.toNNReal_mono H.1) _ ha
      have hB := stop_past h r a R ht hu
      let _ := ℱ u.toNNReal
      let _ := past B u.toNNReal
      exact hA.inter (measurable_snd hB)
    simp [lt_min_iff,H.1,H.2,min_le_iff]
  refine ⟨∅,by let _ := 𝒢 u.toNNReal;exact MeasurableSet.empty,.of_forall fun w => ?_⟩
  simp only [notMem_empty,mem_ofPred_eq,lt_min_iff,min_le_iff,false_iff]
  rintro ⟨_,h₁,h₂,h₃⟩
  exact H ⟨h₁.resolve_right h₃.not_ge,h₂⟩

end FlagAreas.Lamperti
