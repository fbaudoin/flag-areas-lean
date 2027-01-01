module

public import Mathlib.MeasureTheory.Function.FactorsThrough
public import FlagAreas.Gaussian.JointLaw

/-! Conditional expectations for indistinguishable histories of the pivot weights. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Patching FlagAreas.Gaussian
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Immersion

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {Y Z : ℝ → Ω → Coord n} {T : ℝ≥0}
    {A : ℝ → Ω → State n} {B : Cov n}

def record (Y : ℝ → Ω → Coord n) (T : ℝ≥0) (x : Ω) (s : ℝ≥0) := Y (min s T) x

omit m in
theorem history_eq (Y : ℝ → Ω → Coord n) (T : ℝ≥0) :
    history Y T = MeasurableSpace.comap (record Y T) inferInstance := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨J,hJ,f,hf,rfl⟩
    let _ := MeasurableSpace.comap (record Y T) inferInstance
    apply Finset.measurableSet_biInter
    intro i hi
    obtain ⟨S,hS,e⟩ := hf i hi
    rw [← e]
    refine ⟨(fun z => z i) ⁻¹' S,measurable_pi_apply i hS,?_⟩
    ext x
    simp only [mem_preimage,record,min_eq_left (NNReal.coe_le_coe.mpr (show i ≤ T from hJ hi))]
  let _ := history Y T
  have H : Measurable (record Y T) := Measurable.of_eval fun s =>
    past_meas Y (min s T).val_nonneg (NNReal.coe_le_coe.mpr (min_le_right _ _))
  exact H.comap_le

variable [IsProbabilityMeasure P]

theorem history_congr (hy : Observed ℱ Y) (hz : Observed ℱ Z)
    (he : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → Y t x = Z t x)
    {f : Ω → ℂ} (T : ℝ≥0) :
    P[f | history Y T] =ᵐ[P] P[f | history Z T] := by
  by_cases hf : Integrable f P
  case neg => simp [condExp_of_not_integrable hf]
  have hy' := (history_le hy T).trans (ℱ.le T)
  have hz' := (history_le hz T).trans (ℱ.le T)
  have eq : record Y T =ᵐ[P] record Z T := he.mono fun _ hx => funext fun _ =>
    hx _ (le_min (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
  apply ae_eq_condExp_of_forall_setIntegral_eq hz' hf (fun _ _ _ =>
    integrable_condExp.integrableOn)
  · intro E hE _
    rw [history_eq] at hE
    obtain ⟨D,hD,rfl⟩ := hE
    have H : MeasurableSet[history Y T] (record Y T ⁻¹' D) := by
      rw [history_eq]
      exact ⟨D,hD,rfl⟩
    have K : record Z T ⁻¹' D =ᵐ[P] record Y T ⁻¹' D :=
      eq.mono fun _ hx => by simp [hx]
    rw [Measure.restrict_congr_set K,setIntegral_condExp hy' hf H]
  have H : StronglyMeasurable[history Y T] P[f | history Y T] := stronglyMeasurable_condExp
  let g := P[f | history Y T]
  change StronglyMeasurable[history Y T] g at H
  rw [history_eq] at H
  obtain ⟨k,hk,h⟩ := H.exists_eq_measurable_comp
  change AEStronglyMeasurable[history Z T] g P
  rw [history_eq,h]
  exact ⟨k ∘ record Z T,hk.comp_measurable (Measurable.of_comap_le le_rfl),
    eq.mono fun _ hx => congrArg k hx⟩

omit m in
theorem covariance_congr {x : Ω} (he : ∀ t, 0 ≤ t → Y t x = Z t x)
    (B : Cov n) (T : ℝ≥0) : covariance B Y T x = covariance B Z T x := by
  funext i j
  simp only [covariance,intervalIntegral.integral_of_le T.coe_nonneg]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only [he t ht.1.le]

theorem formula_congr (hy : Observed ℱ Y) (hz : Observed ℱ Z)
    (he : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → Y t x = Z t x)
    (h : Formula B P Y A) : Formula B P Z A := by
  intro T u
  refine (history_congr hy hz he T).symm.trans ((h T u).trans ?_)
  filter_upwards [he] with x hx
  simp only [covariance_congr hx B T]

theorem mesh_congr (hy : Observed ℱ Y) (hz : Observed ℱ Z)
    (he : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → Y t x = Z t x)
    (h : MeshFormula B P Y A) : MeshFormula B P Z A := by
  intro τ d T hτ ht w
  refine (history_congr hy hz he T).symm.trans ((h hτ ht w).trans ?_)
  filter_upwards [he] with x hx
  apply congrArg (fun c => jointExp c w)
  funext i
  simp only [blockCov,covariance_congr hx B]

end FlagAreas.Immersion
