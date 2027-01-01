module

public import FlagAreas.Lamperti.Normal

/-! Independent Gaussian increments for the radial skew product. -/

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

variable [IsProbabilityMeasure P] {Z : ℝ → Ω → Row n} {A : Set Ω} {L : Form n}

/-- Brownian motion in complex Euclidean space, with generator half the real Laplacian. -/
structure Brownian (P : Measure Ω) (Z : ℝ → Ω → Row n) (z : Row n) : Prop where
  obs : ∀ t, 0 ≤ t → Measurable (Z t)
  paths : ∀ᵐ w ∂P, Z 0 w = z ∧ ContinuousOn (fun t => Z t w) (Ici 0)
  law : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
    HasLaw (fun w => Z t w - Z s w) (normal n (t-s).toNNReal) P
  indep : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
    IndepFun (fun w => Z t w - Z s w) (history Z s) P

theorem Heat.restrict (h : Heat P Z) (hs : 0 ≤ s) (hst : s ≤ t)
    (ha : MeasurableSet[known Z s] A) :
    (P.restrict A).map (fun w => Z t w - Z s w) = P A • normal n (t-s).toNNReal := by
  have : IsFiniteMeasure (P A • normal n (t-s).toNNReal) :=
    ⟨by simp⟩
  apply Measure.ext_of_charFunDual
  funext K
  rw [charFunDual_apply,charFunDual_apply,
    integral_map (show Measurable (fun w => Z t w - Z s w) from (h.meas t).sub (h.meas s)).aemeasurable (by fun_prop),integral_smul_measure]
  change _ = (P A).toReal • charFunDual (normal n (t-s).toNNReal) K
  rw [normal_char,Real.coe_toNNReal _ (sub_nonneg.mpr hst)]
  simp_rw [← dual_wave]
  rw [h.increment _ hs hst ha,setIntegral_const]
  rfl

theorem Heat.brownian (h : Heat P Z) (hi : ∀ᵐ w ∂P, Z 0 w = z) : Brownian P Z z := by
  have H (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      P.map (fun w => Z t w - Z s w) = normal n (t-s).toNNReal := by
    have hu : MeasurableSet[known Z s] univ := by let _ := known Z s;exact MeasurableSet.univ
    simpa using h.restrict hs hst hu
  refine ⟨fun t _ => h.meas t,hi.mono fun w hw => ⟨hw,(h.cont w).continuousOn⟩,
    fun hs hst => ⟨((h.meas _).sub (h.meas _)).aemeasurable,H _ _ hs hst⟩,?_⟩
  intro s t hs hst
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro U V hu hv
  have ha : MeasurableSet[known Z s] (history Z s ⁻¹' V) := ⟨V,hv,rfl⟩
  have he := congrArg (fun μ : Measure (Row n) => μ U) (h.restrict hs hst ha)
  have hm : Measurable (fun w => Z t w - Z s w) := (h.meas t).sub (h.meas s)
  simp only [Measure.map_apply hm hu,Measure.restrict_apply (hm hu),smul_apply,
    smul_eq_mul] at he
  rw [he,mul_comm,← H s t hs hst,Measure.map_apply hm hu]

theorem skew_brownian (hn : 2 ≤ n) (hne : ∀ i, z i ≠ 0) :
    ∃ (P : ProbabilityMeasure (Construction.Sample n)) (ℱ : Filtration ℝ≥0
        (inferInstance : MeasurableSpace (Construction.Sample n))), ∃ X G B, ∃ (r : ℝ) (u : Row n),
      Round P ℱ X G u ∧ Driver wiener B ∧ 0 < r ∧ r • u = z ∧
      Brownian ((P : Measure _).prod wiener) (process B r G) z ∧
      Skew ((P : Measure _).prod wiener) (process B r G) (τ n B r) z := by
  obtain ⟨P,ℱ,X,G,B,r,u,p,h,hr,he,H⟩ := skew_exists hn hne
  exact ⟨P,ℱ,X,G,B,r,u,p,h,hr,he,(heat hn p h r).brownian (H.paths.mono fun _ hw => hw.1),H⟩

end FlagAreas.Lamperti
