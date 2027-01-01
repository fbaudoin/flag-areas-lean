module

public import FlagAreas.Normal.Typical

/-! Restarting a localized martingale test at a deterministic time. -/

open Filter Topology MeasureTheory Set
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F G : ℝ → Ω → E}

def later (ℱ : Filtration ℝ≥0 m) (s : ℝ≥0) : Filtration ℝ≥0 m where
  seq t := ℱ (s+t)
  mono' _ _ h := ℱ.mono (add_le_add_right h _)
  le' _ := ℱ.le _

def offset (s : ℝ≥0) (F : ℝ → Ω → E) (t : ℝ) := F (s+t)

omit [CompleteSpace E] in
theorem later_martingale {M : ℝ≥0 → Ω → E} (h : Martingale M ℱ P) (s : ℝ≥0) :
    Martingale (fun t => M (s+t)) (later ℱ s) P :=
  ⟨fun t => h.stronglyAdapted (s+t),fun hst => h.condExp_ae_eq (add_le_add_right hst s)⟩

omit m [CompleteSpace E] in
theorem offset_integral (s t : ℝ≥0) (x : Ω)
    (hc : ContinuousOn (fun u => G u x) (Ici 0)) :
    accumulated (offset s G) t x = accumulated G (s+t : ℝ≥0) x - accumulated G s x := by
  let f (u : ℝ) := G (max u 0) x
  have H : Continuous f := hc.comp_continuous (continuous_id.max continuous_const)
    fun u => le_max_right u 0
  have he : accumulated (offset s G) t x = ∫ u in (0:ℝ)..t, f (s+u) := by
    unfold accumulated
    have ht : (0:ℝ) ≤ t := t.val_nonneg
    rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    simp only [offset,f,max_eq_left hu.1.le,max_eq_left (add_nonneg (show (0:ℝ) ≤ s from s.val_nonneg) hu.1.le)]
  rw [he,intervalIntegral.integral_comp_add_left,add_zero,eq_sub_iff_add_eq,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (H.intervalIntegrable _ _)
    (H.intervalIntegrable _ _)

variable [IsProbabilityMeasure P]

theorem restart (s : ℝ≥0) (h : LocalTest P ℱ F G)
    (hm : StronglyMeasurable[ℱ s] (F s)) (hi : Integrable (F s) P)
    (hc : ∀ᵐ x ∂P, ContinuousOn (fun u => G u x) (Ici 0)) :
    LocalTest P (later ℱ s) (offset s F) (offset s G) := by
  obtain ⟨τ,hτ,M,hM,he⟩ := h
  have hm' : StronglyMeasurable[later ℱ s ⊥] (F s) := by
    change StronglyMeasurable[ℱ (s+0)] (F s)
    rwa [add_zero]
  have H (k : ℕ) := ((later_martingale (hM k) s).sub
    (martingale_const_fun (later ℱ s) P (by
      change StronglyMeasurable[ℱ (s+0)] (M k s)
      rw [add_zero];exact (hM k).stronglyAdapted s) ((hM k).integrable s))).add
      (martingale_const_fun (later ℱ s) P hm' hi)
  refine ⟨fun k x => τ k x - s,?_,_,H,?_⟩
  · filter_upwards [hτ] with x hx
    apply tendsto_atTop.2
    intro b
    filter_upwards [hx.eventually (eventually_ge_atTop (b+s))] with k hk
    exact le_tsub_of_add_le_right hk
  filter_upwards [he,hc] with x hx hcx k t
  change M k (s+t) x - M k s x + F s x = _
  conv_rhs => unfold compensated
  rw [hx,hx,offset_integral _ _ _ hcx,offset,← NNReal.coe_add]
  rcases le_total (τ k x) s with hle|hle
  · rw [min_eq_right (hle.trans (le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ t))),
      min_eq_right hle,tsub_eq_zero_of_le hle,min_eq_right (show (0:ℝ≥0) ≤ t from bot_le),add_zero]
    abel
  rw [min_eq_left hle,show s + min t (τ k x - s) = min (s+t) (τ k x) by
    rw [add_min,add_tsub_cancel_of_le hle]]
  unfold compensated
  abel

open FlagAreas.Geometry

variable {n : ℕ} {X : ℝ → Ω → FullFlag n}

def after (s : ℝ≥0) (X : ℝ → Ω → FullFlag n) (t : ℝ) := X (s+t)

theorem Diffusion.restart (p : Diffusion P ℱ X) (s : ℝ≥0) :
    Diffusion P (later ℱ s) (after s X) := by
  constructor
  · intro t
    change Measurable[ℱ (s+t)] (X (s+(t:ℝ)))
    rw [← NNReal.coe_add]
    exact p.adapted _
  · filter_upwards [p.paths] with x hx
    exact hx.comp (f := fun t : ℝ => s+t) (by fun_prop) fun _ ht => add_nonneg s.val_nonneg ht
  intro f h
  have hc := smooth_cont h
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact Normal.restart s (p.problem f h)
    (hc.measurable.comp (p.adapted s)).stronglyMeasurable
    ((integrable_const C).mono' (hc.measurable.comp
      (p.observed s.val_nonneg)).aestronglyMeasurable (.of_forall fun _ => hC _ trivial))
    (p.paths.mono fun _ hx => (gen_cont h).comp_continuousOn hx)

theorem Diffusion.no_return (p : Diffusion P ℱ X) (s : ℝ≥0) (r j : Fin n) :
    ∀ᵐ x ∂P, 0 < (X s x).weights r j → ∀ t : ℝ, s ≤ t → 0 < (X t x).weights r j := by
  let Y (t : ℝ) (x : Ω) := (after s X t x).weights r j
  have hd : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast r.pos)
  have q := p.restart s
  have hm : Measurable[later ℱ s 0] (Y 0) := (weight_cont r j).measurable.comp (q.adapted 0)
  have paths : ∀ᵐ x ∂P, ContinuousOn (fun t => Y t x) (Ici 0) ∧
      ∀ t, 0 ≤ t → Y t x ∈ Icc (0:ℝ) 1 := by
    filter_upwards [q.paths] with x hx
    refine ⟨(weight_cont r j).comp_continuousOn hx,fun t _ => ?_⟩
    obtain ⟨V,hV⟩ := flag_surjective (after s X t x)
    unfold Y
    rw [← hV,flag_weights]
    exact weights_mem _ _ _
  filter_upwards [positive_persists hd hm paths (q.problem.barrier r j)] with x h hi t ht
  have h0 : 0 < Y 0 x := by simpa [Y,after] using hi
  simpa [Y,after] using h h0 (t-s) (sub_nonneg.mpr ht)

end FlagAreas.Normal
