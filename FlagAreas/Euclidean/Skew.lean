module

public import FlagAreas.Euclidean.Limits

/-! Existence of the skew product with the two winding limits. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Clock
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Euclidean

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}
    {r t s : ℝ} {z : Row n} {G : Ω → Pinned.Path n}

open Construction

structure Round (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 m)
    (X : ℝ → Ω → Row n) (G : Ω → Pinned.Path n) (z : Row n) : Prop where
  diffusion : Diffusion 1 P ℱ X
  meas : Measurable G
  paths : ∀ᵐ ω ∂P, Pinned.Good z (G ω) ∧ ∀ s, 0 ≤ s → G ω s = (X s ω,wind X s ω)
  limit : Tendsto (fun t => P.toProbabilityMeasure.map (fun x => t⁻¹ • angle G t x))
    atTop (𝓝 (limitLaw n))

theorem round_exists (hn : 2 ≤ n) (hz : OnSphere z) (hne : ∀ i, z i ≠ 0) :
    ∃ (P : ProbabilityMeasure (Sample n)) (ℱ : Filtration ℝ≥0
      (inferInstance : MeasurableSpace (Sample n))), ∃ X G, Round P ℱ X G z := by
  obtain ⟨P,ℱ,X,p,ha,_,hl⟩ := sphere_diffusion hn 1 z hz hne
  obtain ⟨G,hm,hg⟩ := Pinned.path_version p (ha.mono fun _ h => h.2.1)
  refine ⟨P,ℱ,X,G,p,hm,?_,hl.congr' ?_⟩
  · filter_upwards [ha,p.paths,hg] with ω hw hp h
    refine ⟨⟨by simp [h,hw.1],fun s => ?_,fun s => ?_⟩,fun s hs => by rw [h,max_eq_left hs]⟩
    · rw [h]
      exact ⟨hp.2 _ (le_max_right _ _),fun i => (hw.2.2 _ (le_max_right _ _) i).2⟩
    · rw [h]
      exact fun i => (hw.2.2 _ (le_max_right _ _) i).1
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  apply Subtype.ext
  apply Measure.map_congr
  filter_upwards [hg] with ω h
  simp [angle,h,ht]

structure Skew (P : Measure (Ω × Γ)) [IsProbabilityMeasure P]
    (Z : ℝ → Ω × Γ → Row n) (A : ℝ → Γ → ℝ) (w : Row n) : Prop where
  obs : ∀ t, Measurable (Z t)
  paths : ∀ᵐ p ∂P, Z 0 p = w ∧ Continuous (fun t => Z t p) ∧
    (∀ s i, Z s p i ≠ 0) ∧
    (∀ t, 0 ≤ t → A t p.2 = ∫ s in (0:ℝ)..t, (square (Z s p))⁻¹) ∧
    Tendsto (fun t => A t p.2 / log t) atTop (𝓝 (2*speed n)⁻¹)
  random_limit : Tendsto (fun t => P.toProbabilityMeasure.map
    (fun p => (A t p.2)⁻¹ • wind Z t p)) atTop (𝓝 (limitLaw n))
  log_limit : Tendsto (fun t => P.toProbabilityMeasure.map
    (fun p => (2 / log t) • wind Z t p)) atTop (𝓝 (standard n))

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ℱ : Filtration ℝ≥0 m}
    {X : ℝ → Ω → Row n}

theorem Round.skew (p : Round P ℱ X G z) (hn : 2 ≤ n) (h : Driver Q B) (hr : 0 < r) :
    Skew (P.prod Q) (process B r G) (τ n B r) (r • z) := by
  have ha := p.paths.mono fun _ h => h.1
  obtain ⟨h₁,h₂⟩ := wind_limits hn h r p.meas ha p.limit
  refine ⟨process_meas hn h r p.meas,?_,h₁,h₂⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha] with w hw
  refine ⟨start hn h (p := w) hr hw,process_cont hn h _ _ _,nonzero (p := w) hw B r,
    fun _ ht => clock_eq hn h (p := w) hw r ht,?_⟩
  refine (h.clock_limit (speed_pos hn) r w.2).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [τ,max_eq_left ht]

theorem decompose (hne : ∀ i, z i ≠ 0) (hn : 2 ≤ n) :
    ∃ (r : ℝ) (u : Row n), 0 < r ∧ OnSphere u ∧ (∀ i, u i ≠ 0) ∧ r • u = z := by
  have hs : 0 < square z := by
    have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    exact Finset.sum_pos (fun i _ => pow_pos (norm_pos_iff.mpr (hne i)) _) Finset.univ_nonempty
  have hr := Real.sqrt_pos.mpr hs
  refine ⟨_,(√(square z))⁻¹ • z,hr,?_,fun i => smul_ne_zero (inv_ne_zero hr.ne') (hne i),
    smul_inv_smul₀ hr.ne' _⟩
  simp only [OnSphere,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
    mul_pow,← Finset.mul_sum,inv_pow,Real.sq_sqrt hs.le]
  exact inv_mul_cancel₀ hs.ne'

theorem skew_exists (hn : 2 ≤ n) (hne : ∀ i, z i ≠ 0) :
    ∃ (P : ProbabilityMeasure (Sample n)) (ℱ : Filtration ℝ≥0
        (inferInstance : MeasurableSpace (Sample n))), ∃ X G B, ∃ (r : ℝ) (u : Row n),
      Round P ℱ X G u ∧ Driver wiener B ∧ 0 < r ∧ r • u = z ∧
      Skew ((P : Measure _).prod wiener) (process B r G) (τ n B r) z := by
  obtain ⟨r,u,hr,hu,hne',rfl⟩ := decompose hne hn
  obtain ⟨P,ℱ,X,G,p⟩ := round_exists hn hu hne'
  obtain ⟨B,h⟩ := driver_exists
  exact ⟨P,ℱ,X,G,B,r,u,p,h,hr,rfl,p.skew hn h hr⟩

end FlagAreas.Euclidean
