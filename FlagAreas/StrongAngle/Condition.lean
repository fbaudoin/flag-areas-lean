module

public import FlagAreas.StrongAngle.Flag
public import FlagAreas.Gaussian.Whole

/-! Transfer of conditional expectations by the joint path law. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongAngle

open ProbabilityTheory
open SkewProduct (together)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t : ℝ} [IsProbabilityMeasure P] {c : Rates n}

open StrongRadial (History lower)
variable {Γ : Type*} [m' : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 m'} {Y : Noise n Γ} {Z : ℝ → Γ → Coord n}
    {A : ℝ → Ω → State n} {D : ℝ → Γ → State n}

open Gaussian
abbrev Pair (n : ℕ) := (ℝ≥0 → Coord n) × (ℝ≥0 → State n)


variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {u : Ω → E} {v : Γ → E} {f : E → ℂ} {g : F → ℂ} {r : E → F}

theorem condition_law (hu : Measurable u) (hv : Measurable v) (h : Q.map v = P.map u)
    (hf : Measurable f) (hr : Measurable r) (hg : Measurable g)
    (hi : Integrable (f ∘ u) P)
    (he : P[f ∘ u | MeasurableSpace.comap (r ∘ u) inferInstance] =ᵐ[P] g ∘ r ∘ u) :
    Q[f ∘ v | MeasurableSpace.comap (r ∘ v) inferInstance] =ᵐ[Q] g ∘ r ∘ v := by
  have K {k : E → ℂ} (hk : Measurable k) (hi : Integrable (k ∘ u) P) : Integrable (k ∘ v) Q := by
    rw [← integrable_map_measure hk.aestronglyMeasurable hv.aemeasurable,h,
      integrable_map_measure hk.aestronglyMeasurable hu.aemeasurable]
    exact hi
  have J {k : E → ℂ} (hk : Measurable k) (S : Set F) (hs : MeasurableSet S) :
      ∫ x in (r ∘ v) ⁻¹' S, (k ∘ v) x ∂Q = ∫ x in (r ∘ u) ⁻¹' S, (k ∘ u) x ∂P := by
    have H := congrArg (fun μ : Measure E => ∫ z in r ⁻¹' S, k z ∂μ) h
    simp only [Measure.restrict_map hv (hr hs),Measure.restrict_map hu (hr hs),
      integral_map hv.aemeasurable hk.aestronglyMeasurable,
      integral_map hu.aemeasurable hk.aestronglyMeasurable] at H
    exact H
  symm
  have hgi : Integrable ((g ∘ r) ∘ u) P := integrable_condExp.congr he
  refine ae_eq_condExp_of_forall_setIntegral_eq (hr.comp hv).comap_le (K hf hi)
    (fun _ _ _ => (K (hg.comp hr) hgi).integrableOn) ?_ ?_
  · rintro _ ⟨S,hs,rfl⟩ _
    refine (J (hg.comp hr) S hs).trans (Eq.trans ?_ (J hf S hs).symm)
    have hm : MeasurableSet[MeasurableSpace.comap (r ∘ u) inferInstance] ((r ∘ u) ⁻¹' S) :=
      ⟨S,hs,rfl⟩
    exact (integral_congr_ae (ae_restrict_of_ae he.symm)).trans
      (setIntegral_condExp (hr.comp hu).comap_le hi hm)
  exact (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable.aestronglyMeasurable


abbrev Radial (n : ℕ) := ℝ≥0 → Coord n

def readCov (a : ℝ≥0) (z : Radial n) : Cov n :=
  fun i j => if i = j then limUnder atTop
    (left (fun s => (1 - z s.toNNReal i) / z s.toNNReal i) (Mesh.uniform a)) else (a:ℝ)

theorem read_meas (a : ℝ≥0) : Measurable (readCov (n := n) a) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  by_cases e : i = j
  · simp only [readCov,e,↓reduceIte]
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.limUnder
    intro N
    apply Measurable.stronglyMeasurable
    unfold left
    refine Finset.measurable_fun_sum _ fun k _ => ?_
    have H (s : ℝ≥0) : Measurable (fun z : Radial n => z s j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply s)
    exact ((measurable_const.sub (H _)).div (H _)).mul_const _
  simp only [readCov,e,↓reduceIte]
  exact measurable_const

omit m in
theorem read_eq {a T : ℝ≥0} (ha : a ≤ T) {x : Ω}
    (hc : ContinuousOn (fun s => X s x) (Ici 0)) (hp : ∀ s, 0 ≤ s → ∀ i, 0 < X s x i) :
    readCov a (Immersion.record X T x) = covariance 0 X a x := by
  funext i j
  rw [horizontal_covariance]
  by_cases h : i = j
  · simp only [readCov,h,↓reduceIte]
    let g : ℝ → ℝ := fun s => X (min s.toNNReal T) x j
    have hg : Continuous g := (continuous_apply j).comp
      (hc.comp_continuous (NNReal.continuous_coe.comp (continuous_real_toNNReal.min continuous_const))
        fun s => (min s.toNNReal T).coe_nonneg)
    have H := Driver.riemann ((continuous_const.sub hg).div hg
      (fun s => (hp _ (min s.toNNReal T).coe_nonneg j).ne')) a.coe_nonneg (Mesh.uniform a)
      (g := fun s => (1 - g s) / g s)
    refine H.limUnder_eq.trans ?_
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le a.coe_nonneg] at hs
    simp only [g,Real.coe_toNNReal _ hs.1,min_eq_left (hs.2.trans (NNReal.coe_le_coe.mpr ha))]
  simp [readCov,h]

def discount {d : ℕ} (τ : ℕ → ℝ≥0) (w : Frequencies n d) (z : Radial n) :=
  jointExp (fun i => readCov (τ (i.val+1)) z - readCov (τ i.val) z) w

theorem discount_meas {d : ℕ} (τ : ℕ → ℝ≥0) (w : Frequencies n d) :
    Measurable (discount τ w) := by
  have H (a : ℝ≥0) (i j : Fin n) : Measurable (fun z : Radial n => readCov a z i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (read_meas a))
  unfold discount jointExp quadratic
  simp only [Pi.sub_apply]
  fun_prop


variable {d : ℕ} {τ : ℕ → ℝ≥0} {T : ℝ≥0}

omit m in
theorem discount_eq (hτ : Monotone τ) (ht : τ d ≤ T) (w : Frequencies n d)
    {x : Ω} (hc : ContinuousOn (fun s => X s x) (Ici 0)) (hp : ∀ s, 0 ≤ s → ∀ i, 0 < X s x i) :
    discount τ w (Immersion.record X T x) = jointExp (blockCov 0 X τ d x) w := by
  unfold discount blockCov
  refine congrArg (fun C => jointExp C w) (funext fun i => ?_)
  rw [read_eq ((hτ i.isLt).trans ht) hc hp,read_eq ((hτ i.isLt.le).trans ht) hc hp]

def test (τ : ℕ → ℝ≥0) (w : Frequencies n d) (z : Pair n) :=
  jointPhase w (fun i => z.2 (τ (i.val+1)) - z.2 (τ i.val))

def past (T : ℝ≥0) (z : Pair n) : Radial n := fun s => z.1 (min s T)

theorem test_meas (τ : ℕ → ℝ≥0) (w : Frequencies n d) : Measurable (test τ w) := by
  have hc : Continuous (jointPhase w) := by unfold jointPhase; fun_prop
  have H (s : ℝ≥0) : Measurable (fun z : Pair n => z.2 s) :=
    (measurable_pi_apply s).comp measurable_snd
  exact hc.measurable.comp (Measurable.of_eval fun i => (H _).sub (H _))

theorem past_meas (T : ℝ≥0) : Measurable (past (n := n) T) :=
  Measurable.of_eval fun s => (measurable_pi_apply (min s T)).comp measurable_fst

theorem mesh_law (hu : Measurable (joint X A)) (hv : Measurable (joint Z D))
    (h : Q.map (joint Z D) = P.map (joint X A))
    (hx : ∀ᵐ x ∂P, ContinuousOn (fun s => X s x) (Ici 0) ∧ ∀ s, 0 ≤ s → ∀ i, 0 < X s x i)
    (hz : ∀ᵐ x ∂Q, ContinuousOn (fun s => Z s x) (Ici 0) ∧ ∀ s, 0 ≤ s → ∀ i, 0 < Z s x i)
    (e : MeshFormula 0 P X A) : MeshFormula 0 Q Z D := by
  intro τ d T hτ ht w
  have H := e hτ ht w
  rw [Immersion.history_eq] at H ⊢
  have H' : P[test τ w ∘ joint X A | MeasurableSpace.comap (past T ∘ joint X A) inferInstance]
      =ᵐ[P] discount τ w ∘ past T ∘ joint X A := by
    refine H.trans ?_
    filter_upwards [hx] with x hc
    exact (discount_eq hτ ht w hc.1 hc.2).symm
  have hi : Integrable (test τ w ∘ joint X A) P :=
    (integrable_const (1:ℝ)).mono' ((test_meas τ w).comp hu).aestronglyMeasurable
      (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  refine (condition_law hu hv h (test_meas τ w) (past_meas T) (discount_meas τ w) hi H').trans ?_
  filter_upwards [hz] with x hc
  exact discount_eq hτ ht w hc.1 hc.2


open scoped FlagAreas.Normal
theorem Solution.mesh (hn : 2 ≤ n) (p : Solution P ℱ X B (off n) A)
    (hi : ∀ᵐ x ∂P, Dirichlet.inside (X 0 x)) : MeshFormula 0 P X A := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨W,q,h,h₀⟩ := p.reference hi 0
  obtain ⟨D,U,C,Y,H,_,hd,_,_,_⟩ := Immersion.realize hn ⟨P,inferInstance⟩ q h
  change Immersion.System P ℱ 0 W D U C Y at H
  have e := p.flag H (Measure.map_congr h₀)
  have hz : Patching.Observed ℱ (flagWeights W 0) := by
    intro t ht
    rw [Real.toNNReal_of_nonneg ht]
    exact (Normal.pivot_cont 0).measurable.comp (q.adapted ⟨t,ht⟩)
  have md (a : ℝ≥0) : Measurable (D a) := (hd a).mono (ℱ.le _) le_rfl
  have hm : Measurable (joint (flagWeights W 0) D) :=
    (Measurable.of_eval fun a => (Normal.pivot_cont 0).measurable.comp
      (q.observed a.coe_nonneg)).prodMk (Measurable.of_eval md)
  have hc : ∀ᵐ x ∂P, ContinuousOn (fun s => flagWeights W 0 s x) (Ici 0) ∧
      ∀ s, 0 ≤ s → ∀ i, 0 < flagWeights W 0 s x i := by
    filter_upwards [q.paths,q.random_nonexit h] with x hx he
    exact ⟨(Normal.pivot_cont 0).comp_continuousOn hx,he⟩
  intro τ d T hτ ht w
  exact mesh_law hm p.meas e.symm hc p.radial.paths
    (ConditionalIncrements.formula H.increments hz md) hτ ht w

theorem Solution.gaussian (hn : 2 ≤ n) (p : Solution P ℱ X B (off n) A)
    (hi : ∀ᵐ x ∂P, Dirichlet.inside (X 0 x)) :
    ConditionalIncrements 0 P X A ∧ WholeIncrements 0 P X A := by
  have hm (a : ℝ≥0) : Measurable (A a) := (p.angular.seen a).mono (ℱ.le _) le_rfl
  exact ⟨MeshFormula.conditional (Solution.mesh hn p hi) p.radial.seen hm (fun _ _ => rfl),
    MeshFormula.whole (Solution.mesh hn p hi) p.radial.seen hm (fun _ _ => rfl)⟩

end FlagAreas.StrongAngle
