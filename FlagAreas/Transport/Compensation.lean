module

public import FlagAreas.Transport.Canonical

/-! Adapted compensation for tests of almost surely continuous frames. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Transport

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

open PathArea Construction.Dyadic Construction FlagAreas.Normal Symmetry
variable {F G : Frame n → ℂ} {D : Directions n} {Z : Ω → Torus n}

def cost (U : ℝ → Ω → Frame n) (F G : Frame n → ℂ) :=
  compensated (fun t x => F (U t x)) (fun t x => G (U t x))

omit [IsProbabilityMeasure P] in
theorem adapted_cost (p : ContinuousFrame P ℱ U) (hf : Continuous F) (hg : Continuous G) :
    ∃ Y : ℝ → Ω → ℂ, (∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (Y t)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω = cost U F G t ω := by
  let L (t u : ℝ) (x : Ω) :=
    version (fun r => G (U (min r t) x)) (max u 0)
  let Y (t : ℝ) (x : Ω) := F (U t x) - ∫ u in Ioc (0:ℝ) t, L t u x
  refine ⟨Y,?_,?_⟩
  · intro t
    have hp := SkewProduct.frame_regular p
    have Hf := (hp.seen F hf t).stronglyMeasurable
    have Hg (k i : ℕ) : Measurable[ℱ t] (fun x => G (U (min (point k i) t) x)) := by
      have h := SkewProduct.eval_adapted (s := (t:ℝ)) hp hg
        (le_min (show 0 ≤ point k i by unfold point; positivity) t.val_nonneg) (min_le_right _ _)
      rw [Real.toNNReal_coe] at h
      exact h
    let _ := ℱ t
    have H : StronglyMeasurable (Function.uncurry (L t)) := by
      apply StronglyMeasurable.limUnder
      intro k
      let g (z : ℕ × Ω) := G (U (min (point k z.1) t) z.2)
      have hm : Measurable g := by
        apply measurable_from_prod_countable_right
        intro i
        exact Hg k i
      have hi : Measurable (fun z : ℝ × Ω => idx k (max z.1 0)) := by
        unfold idx
        apply (show Monotone (Nat.floor : ℝ → ℕ) from Nat.floor_mono).measurable.comp
        fun_prop
      exact (hm.comp (hi.prodMk measurable_snd)).stronglyMeasurable
    exact Hf.sub
      (H.integral_prod_left' (μ := MeasureTheory.volume.restrict (Ioc 0 (t:ℝ))))
  filter_upwards [p.paths] with x hx t
  unfold cost Y compensated accumulated
  rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ t from t.val_nonneg)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  simp only [L,max_eq_left hu.1.le]
  have H := ((hg.comp_continuousOn hx u hu.1.le).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨sample_limit hu.1.le,Eventually.of_forall
      fun k => (sample_bounds k hu.1.le).1.1⟩))
  exact (H.congr fun k => congrArg (fun r => G (U r x))
    (min_eq_left ((sample_bounds k hu.1.le).1.2.trans hu.2)).symm).limUnder_eq


omit m in
theorem cost_bound (hf : Continuous F) (hg : Continuous G) (t : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : ℝ → Ω → Frame n) x, ‖cost V F G t x‖ ≤ C := by
  obtain ⟨A,ha⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B,hb⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  let C := max 0 (max A B)
  have hc : 0 ≤ C := le_max_left _ _
  refine ⟨C + C*t,by positivity,fun V x => Patching.comp_bound (C := C) ?_ hc
    (show (t:ℝ) ∈ Icc 0 (t:ℝ) from ⟨t.val_nonneg,le_rfl⟩)⟩
  exact fun _ _ => ⟨(ha _ trivial).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hb _ trivial).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem local_of_cost (p : ContinuousFrame P ℱ U) (hf : Continuous F) (hg : Continuous G)
    (h : ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
      ∫ x in A, cost U F G t x - cost U F G s x ∂P = 0) :
    LocalTest P ℱ (fun t x => F (U t x)) (fun t x => G (U t x)) := by
  obtain ⟨Y,hy,he⟩ := adapted_cost p hf hg
  have H (t : ℝ≥0) : Y t =ᵐ[P] cost U F G t := he.mono fun _ hx => hx t
  have hi (t : ℝ≥0) : Integrable (Y t) P := by
    obtain ⟨C,_,hc⟩ := cost_bound (Ω := Ω) hf hg t
    exact (integrable_const C).mono' ((hy t).mono (ℱ.le t)).aestronglyMeasurable
      ((H t).mono fun x hx => hx.symm ▸ hc U x)
  have hy' : Fair P ℱ Y := by
    refine ⟨hy,hi,fun s t hst A ha => ?_⟩
    rw [← sub_eq_zero, ← integral_sub (hi s).integrableOn (hi t).integrableOn]
    rw [← neg_eq_zero,← integral_neg]
    refine Eq.trans (integral_congr_ae (ae_restrict_of_ae ?_)) (h s t hst A ha)
    filter_upwards [H s,H t] with x hs ht
    simp [hs,ht]
  exact ⟨fun k _ => k,.of_forall fun _ => tendsto_natCast_atTop_atTop,
    _,fun k => (hy'.stop k).martingale,he.mono fun _ hx k t => hx (min t k)⟩

end FlagAreas.Transport
