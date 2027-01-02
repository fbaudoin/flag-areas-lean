module

public import FlagAreas.StrongRadial.Split

/-! The component Brownian motions behind the matrix increment law. -/

open Filter Topology MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

def component (B : Noise n Ω) (i : Axes n) (t : ℝ≥0) : Ω → ℝ := B i.1 i.2 t

def path (B : Noise n Ω) (i : Axes n) (x : Ω) : ℝ≥0 → ℝ := fun t => component B i t x

omit [IsProbabilityMeasure P] in
theorem Brownian.at_time (b : Brownian P ℱ B c) (i : Axes n) (t : ℝ≥0) :
    Measurable[ℱ t] (component B i t) := by
  exact (b.adapted i.1 i.2 t t.coe_nonneg).mono (ℱ.mono Real.toNNReal_coe.le) le_rfl

omit [IsProbabilityMeasure P] in
theorem Brownian.path_meas (b : Brownian P ℱ B c) (i : Axes n) : Measurable (path B i) :=
  Measurable.of_eval fun t => (b.at_time i t).mono (ℱ.le t) le_rfl

theorem Brownian.scalar_event (b : Brownian P ℱ B c) (i : Axes n)
    {s t : ℝ≥0} (ht : s ≤ t) {A : Set Ω} (ha : MeasurableSet[ℱ s] A)
    {D : Set ℝ} (hd : MeasurableSet D) :
    P (((fun x => component B i t x - component B i s x) ⁻¹' D) ∩ A) =
      P ((fun x => component B i t x - component B i s x) ⁻¹' D) * P A := by
  have H := b.law s.coe_nonneg (NNReal.coe_le_coe.mpr ht) (A := A) (ℱ.mono Real.toNNReal_coe.ge _ ha)
  have mD := (measurable_pi_apply (X := fun _ : Axes n => ℝ) i) hd
  have hm := StrongRadial.delta_meas b s.coe_nonneg (NNReal.coe_le_coe.mpr ht)
  have K := b.law s.coe_nonneg (NNReal.coe_le_coe.mpr ht) (A := univ) .univ
  rw [Measure.restrict_univ,measure_univ,one_smul] at K
  change P ((delta B s t ⁻¹' ((fun f : Axes n → ℝ => f i) ⁻¹' D)) ∩ A) =
    P (delta B s t ⁻¹' ((fun f : Axes n → ℝ => f i) ⁻¹' D)) * P A
  rw [← Measure.restrict_apply (hm mD),← Measure.map_apply hm mD,H,
    ← Measure.map_apply hm mD,K,smul_apply,smul_eq_mul,mul_comm]

theorem Brownian.scalar_increments (b : Brownian P ℱ B c) (i : Axes n) :
    HasIndepIncrements (component B i) P := by
  intro d t ht
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S D hD
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert j S hj ih =>
    have hne : j ∉ S := fun h => lt_irrefl _ (hj j h)
    have hD' := fun k (hk : k ∈ S) => hD k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hne,← ih hD',Finset.set_biInter_insert]
    apply b.scalar_event i (ht (Fin.castSucc_le_succ j)) _ (hD j (Finset.mem_insert_self _ _))
    apply MeasurableSet.biInter S.countable_toSet
    intro k hk
    have le := ht (Fin.succ_le_castSucc_iff.mpr (hj k hk))
    exact (((b.at_time i _).mono (ℱ.mono le) le_rfl).sub
      ((b.at_time i _).mono (ℱ.mono ((ht (Fin.castSucc_le_succ k)).trans le)) le_rfl)) (hD' k hk)

theorem Brownian.standard (b : Brownian P ℱ B c) (i : Axes n) (hi : c i = 1) :
    IsBrownianReal (component B i) P := by
  refine ⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw ?_ (b.scalar_increments i),?_⟩
  · intro t
    have H := b.law.coordinate_of_meas (fun _ hs j k => (b.adapted j k _ hs).mono (ℱ.le _) le_rfl)
      (le_refl 0) t.coe_nonneg i.1 i.2
    rw [Prod.mk.eta,hi,one_mul,sub_zero,Real.toNNReal_coe] at H
    exact H.congr (b.paths.mono fun x e => by simp [component,(e i.1 i.2).1])
  · filter_upwards [b.paths] with x e
    exact (e i.1 i.2).2.comp_continuous NNReal.continuous_coe fun t => t.2

end FlagAreas.Driver
