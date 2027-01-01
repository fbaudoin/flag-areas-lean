module

public import FlagAreas.Construction.Dyadic

/-! A fourth moment continuity criterion on every finite horizon. -/

open Filter Topology MeasureTheory Set

@[expose] public noncomputable section

namespace FlagAreas.Construction

open FlagAreas.Construction.Dyadic

variable {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S] [MeasurableSpace S]
    {P : Measure Ω}
    {X : ℝ → Ω → S} {C : ℝ}

structure Fourth (P : Measure Ω) (X : ℝ → Ω → S) (C : ℝ) : Prop where
  pos : 0 ≤ C
  obs : ∀ t, 0 ≤ t → Measurable (X t)
  integrable : ∀ s t, 0 ≤ s → s ≤ t → Integrable (fun ω => dist (X s ω) (X t ω) ^ 4) P
  bound : ∀ s t, 0 ≤ s → s ≤ t →
    (∫ ω, dist (X s ω) (X t ω) ^ 4 ∂P) ≤ C * (t-s)^2

namespace Fourth

variable [IsFiniteMeasure P] (h : Fourth P X C)
include h

theorem tail {s t ε : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (hε : 0 < ε) :
    P.real {ω | ε ≤ dist (X s ω) (X t ω)} ≤ C * (t-s)^2 / ε^4 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity : 0 ≤ ε^4)).trans
    ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => by simp)
      (h.integrable s t hs ht) (ε^4)).trans (h.bound s t hs ht))
  exact fun _ hω => pow_le_pow_left₀ hε.le hω 4

theorem grid_bound (m n : ℕ) :
    P.real {ω | ¬ Fine (fun t => X t ω) m n} ≤
      ((m:ℝ)+1) * C * (2 * (1/2:ℝ)^2 / FlagAreas.Construction.Dyadic.rate^4)^n := by
  let B (k : ℕ) := {ω | FlagAreas.Construction.Dyadic.rate^n ≤ dist (X (point n k) ω) (X (point n (k+1)) ω)}
  let s := Finset.range (m * 2^n + 1)
  have he : {ω | ¬ Fine (fun t => X t ω) m n} ⊆ ⋃ k ∈ s, B k := by
    intro ω hω
    simp only [mem_ofPred, Fine, not_forall, not_le] at hω
    obtain ⟨k,hk,hk'⟩ := hω
    exact mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),hk'.le⟩
  have H (k : ℕ) : P.real (B k) ≤ C * ((1/2:ℝ)^n)^2 / (FlagAreas.Construction.Dyadic.rate^n)^4 := by
    rw [← point_step n k]
    exact h.tail (by unfold point; positivity)
      (sub_nonneg.mp (by rw [point_step]; positivity)) (pow_pos rate_pos _)
  have hc := h.pos
  have hr := rate_pos
  refine (measureReal_mono he (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le s B).trans ?_)
  calc
    _ ≤ ∑ _k ∈ s, C * ((1/2:ℝ)^n)^2 / (FlagAreas.Construction.Dyadic.rate^n)^4 :=
      Finset.sum_le_sum fun k _ => H k
    _ = ((m:ℝ)*2^n+1) * (C * ((1/2:ℝ)^n)^2 / (FlagAreas.Construction.Dyadic.rate^n)^4) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      push_cast
      rfl
    _ ≤ (((m:ℝ)+1)*2^n) * (C * ((1/2:ℝ)^n)^2 / (FlagAreas.Construction.Dyadic.rate^n)^4) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [add_mul, one_mul]
      exact add_le_add_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) _
    _ = _ := by
      rw [div_pow (2 * (1/2:ℝ)^2) _ n, mul_pow, pow_right_comm (1/2:ℝ) n 2, pow_right_comm FlagAreas.Construction.Dyadic.rate n 4]
      ring

theorem good : ∀ᵐ ω ∂P, Good (fun t => X t ω) := by
  apply ae_all_iff.mpr
  intro m
  let bad (n : ℕ) := {ω | ¬ Fine (fun t => X t ω) m n}
  have hs : Summable (fun n => P.real (bad n)) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (h.grid_bound m)
      ((summable_geometric_of_lt_one (by norm_num [FlagAreas.Construction.Dyadic.rate]) (by norm_num [FlagAreas.Construction.Dyadic.rate])).mul_left _)
  have hb : ∑' n, P (bad n) ≠ ⊤ := by
    have H := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs
    simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] at H
    exact H ▸ ENNReal.ofReal_ne_top
  exact (ae_eventually_notMem hb).mono fun _ hω => hω.mono fun _ hn => not_not.mp hn

theorem samples {t : ℝ} (ht : 0 ≤ t) :
    TendstoInMeasure P (fun n => X (sample n t)) atTop (X t) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have H := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).pow 2).const_mul C
  have K := H.div_const (ε^4)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div] at K
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) K
  obtain ⟨⟨hs,hst⟩,hd⟩ := sample_bounds n ht
  exact (h.tail hs hst hε).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hst) hd 2) h.pos) (by positivity))

variable [BorelSpace S] [SecondCountableTopology S]

omit [IsFiniteMeasure P] in
theorem measurable_good : MeasurableSet {ω | Good (fun t => X t ω)} := by
  have hf (m n : ℕ) : MeasurableSet {ω | Fine (fun t => X t ω) m n} := by
    rw [show {ω | Fine (fun t => X t ω) m n} = ⋂ k, ⋂ (_ : k ≤ m*2^n),
        {ω | dist (X (point n k) ω) (X (point n (k+1)) ω) ≤ FlagAreas.Construction.Dyadic.rate^n}
      by ext; simp [Fine]]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le ((h.obs _ (by unfold point; positivity)).dist
        (h.obs _ (by unfold point; positivity))) measurable_const
  rw [show {ω | Good (fun t => X t ω)} =
      ⋂ m, ⋃ N, ⋂ n, ⋂ (_ : n ≥ N), {ω | Fine (fun t => X t ω) m n}
    by ext; simp [Good, eventually_atTop]]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => hf m n

theorem modification [Nonempty S] [CompleteSpace S] :
    ∃ Y : ℝ → Ω → S, (∀ t, Measurable (Y t)) ∧
      (∀ ω, ContinuousOn (fun t => Y t ω) (Ici 0)) ∧ ∀ t, 0 ≤ t → X t =ᵐ[P] Y t := by
  classical
  let G := {ω | Good (fun t => X t ω)}
  let Y (t : ℝ) (ω : Ω) := if ω ∈ G then version (fun s => X s ω) (max t 0) else X 0 ω
  have L (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ ω ∂P, Tendsto (fun n => X (sample n t) ω) atTop (𝓝 (Y t ω)) := by
    filter_upwards [h.good] with ω hω
    simp only [Y, ite_eq_left (show ω ∈ G from hω), max_eq_left ht]
    exact hω.limit t
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro t
    let W (n : ℕ) (ω : Ω) := if ω ∈ G then X (sample n (max t 0)) ω else X 0 ω
    have hw (n : ℕ) : Measurable (W n) :=
      Measurable.ite h.measurable_good (h.obs _ (sample_bounds n (le_max_right t 0)).1.1) (h.obs 0 le_rfl)
    apply measurable_of_tendsto_metrizable' atTop hw
    apply tendsto_pi_nhds.mpr
    intro ω
    by_cases hω : ω ∈ G
    · simp only [W,Y,ite_eq_left hω]
      exact Good.limit hω _
    · simp only [W,Y,ite_eq_right hω]
      exact tendsto_const_nhds
  · intro ω
    by_cases hω : ω ∈ G
    · simp only [Y,ite_eq_left hω]
      exact ((Good.continuous hω).comp_continuous (continuous_id.max continuous_const)
        (fun s => le_max_right s 0)).continuousOn
    · simp only [Y,ite_eq_right hω]
      exact continuousOn_const
  · intro t ht
    exact tendstoInMeasure_ae_unique (h.samples ht) (tendstoInMeasure_of_tendsto_ae
      (fun n => (h.obs _ (sample_bounds n ht).1.1).aestronglyMeasurable) (L t ht))

end Fourth
end FlagAreas.Construction
