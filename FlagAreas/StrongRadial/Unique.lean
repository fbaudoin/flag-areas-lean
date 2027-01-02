module

public import FlagAreas.StrongRadial.Compare

/-! Pathwise uniqueness for the interior simplex equation driven by upper-triangle noise. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongRadial

open FlagAreas.Strong (Bound)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ 𝒢 : Filtration ℝ≥0 m} {X Y : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t T d R δ : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P] {c : Rates n}


variable {S : ℝ → Set Ω} {Y' : ℝ → Ω → Coord n} {B' : Noise n Ω}

theorem initial (p : Solution P ℱ X B c) (g : Guard P ℱ X δ S) (hd : 0 ≤ d)
    (my : Seen ℱ Y T) (hy : ∀ t, t ∈ Icc 0 T → ∀ ω i, Y t ω i ∈ Icc (0:ℝ) 1) :
    Error P X Y S T d 1 := by
  intro k t ht
  apply restrict_bound _ (ℱ.le _ _ (g.meas t ht.1))
  have H : Bound P (fun _ => (1:ℝ)) 1 := ⟨memLp_const _,by simp⟩
  have hm := (((measurable_pi_apply k).comp (p.seen t ht.1)).sub
    ((measurable_pi_apply k).comp (my t ht))).mono (ℱ.le _) le_rfl
  refine (dominate H hm ?_).mono ?_
  · filter_upwards with ω
    rw [abs_one,abs_le]
    obtain ⟨h₁,h₂⟩ := p.box t ht.1 ω k
    obtain ⟨h₃,h₄⟩ := hy t ht ω k
    simp only [Pi.sub_apply,Function.comp_apply]
    constructor <;> linarith
  simpa only [one_mul] using Real.one_le_exp (mul_nonneg hd ht.1)

theorem local_unique (p : Solution P ℱ X B c) (q : Solution P ℱ Y B' c)
    (h0 : X 0 =ᵐ[P] Y 0) (he : Agree (P := P) B B')
    (g : Guard P ℱ X δ S) (f : Guard P ℱ Y δ S)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (ht : 0 ≤ t) (k : Fin n) :
    ∀ᵐ ω ∂P, ω ∈ S t → X t ω k = Y t ω k := by
  let d := 4 * budget c δ t + 1
  have hd : 0 < d := by have := budget_nonneg c δ ht;unfold d;positivity
  have H (l : ℕ) : Error P X Y S t d ((1/2)^l) := by
    induction l with
    | zero =>
      rw [pow_zero]
      exact initial p g hd.le (q.seenOn t) fun s hs => q.box s hs.1
    | succ l ih =>
      rw [pow_succ,mul_one_div]
      exact improve p q h0 he g f hδ (by positivity) hd (by unfold d;linarith) ih
  have K := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have e := ge_of_tendsto (K.mul_const (Real.exp (d*t)))
    (Eventually.of_forall fun l => (H l k t ⟨ht,le_rfl⟩).le)
  rw [zero_mul] at e
  have eq := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (H 0 k t ⟨ht,le_rfl⟩).mem.integrable_sq).mp (le_antisymm e (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [eq] with ω hw ha
  simpa [ha,sub_eq_zero] using hw

theorem fixed (p : Solution P ℱ X B c) (q : Solution P ℱ Y B' c)
    (h0 : X 0 =ᵐ[P] Y 0) (he : Agree (P := P) B B') (ht : 0 ≤ t) :
    X t =ᵐ[P] Y t := by
  have H (l : ℕ) (k : Fin n) := local_unique p q h0 he
    ((p.guard (threshold l)).inter (q.guard (threshold l)))
    (by simpa only [inter_comm (safe Y _ _)] using (q.guard (threshold l)).inter (p.guard (threshold l)))
    (threshold_mem l) ht k
  filter_upwards [p.eventually_safe ht,q.eventually_safe ht,
    ae_all_iff.mpr fun l => ae_all_iff.mpr (H l)] with ω hp hq hw
  obtain ⟨l,hl⟩ := (hp.and hq).exists
  exact funext fun k => hw l k hl

open TopologicalSpace

theorem pathwise (p : Solution P ℱ X B c) (q : Solution P ℱ Y B' c)
    (h0 : X 0 =ᵐ[P] Y 0) (he : Agree (P := P) B B') :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → X t ω = Y t ω := by
  filter_upwards [p.paths,q.paths,ae_all_iff.mpr (fun k => fixed p q h0 he
    (denseSeq ℝ≥0 k).val_nonneg)] with ω hp hq hw
  have H := (denseRange_denseSeq ℝ≥0).equalizer
    (hp.1.comp_continuous NNReal.continuous_coe fun t => t.val_nonneg)
    (hq.1.comp_continuous NNReal.continuous_coe fun t => t.val_nonneg) (funext hw)
  exact fun t ht => congrFun H ⟨t,ht⟩

end FlagAreas.StrongRadial
