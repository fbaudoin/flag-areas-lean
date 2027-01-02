module

public import FlagAreas.Driver.Independence
public import FlagAreas.Strong.Isometry

/-! Second-moment estimates for products of real Brownian increments. -/

open Filter Topology MeasureTheory Set ProbabilityTheory FlagAreas.Area
open scoped NNReal ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {B : Noise n Ω} [IsProbabilityMeasure P]
    {s t u v : ℝ}

def diff (B : Noise n Ω) (i : Axes n) (s t : ℝ) (x : Ω) := delta B s t x i

def prodDiff (B : Noise n Ω) (i j : Axes n) (s t : ℝ) (x : Ω) :=
  diff B i s t x * diff B j s t x

theorem Brownian.diff_law (b : Brownian P ℱ B 1) (hs : 0 ≤ s) (ht : s ≤ t) (i : Axes n) :
    HasLaw (diff B i s t) (gaussianReal 0 (t-s).toNNReal) P := by
  unfold diff delta
  simpa only [Pi.one_apply,one_mul] using b.law.coordinate_of_meas
    (fun _ hu i j => (b.adapted i j _ hu).mono (ℱ.le _) le_rfl) hs ht i.1 i.2

theorem Brownian.diff_indep (b : Brownian P ℱ B 1) (hs : 0 ≤ s) (ht : s ≤ t)
    {i j : Axes n} (h : i ≠ j) : IndepFun (diff B i s t) (diff B j s t) P := by
  have H : Measurable (fun z : ℝ≥0 → ℝ => z t.toNNReal - z s.toNNReal) := by fun_prop
  have K := (b.independent.indepFun h).comp H H
  unfold diff delta
  simpa only [Function.comp_def,path,component,Real.coe_toNNReal _ hs,
    Real.coe_toNNReal _ (hs.trans ht)] using K

theorem Brownian.prod_mean (b : Brownian P ℱ B 1) (hs : 0 ≤ s) (ht : s ≤ t) (i j : Axes n) :
    (∫ x, prodDiff B i j s t x ∂P) = if i = j then t-s else 0 := by
  have L := b.diff_law hs ht i
  by_cases h : i = j
  · subst j
    simp only [prodDiff,← sq,ite_true]
    refine (L.integral_comp (f := fun x => x^2) (by fun_prop)).trans ?_
    have e := variance_fun_id_gaussianReal (μ := 0) (v := (t-s).toNNReal)
    rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable,integral_id_gaussianReal] at e
    simpa [Real.coe_toNNReal _ (sub_nonneg.mpr ht)] using e
  have hz : (∫ x, diff B i s t x ∂P) = 0 :=
    (L.integral_comp (f := fun x => x) measurable_id.aestronglyMeasurable).trans
      integral_id_gaussianReal
  rw [ite_eq_right h]
  refine ((b.diff_indep hs ht h).integral_mul_eq_mul_integral L.aemeasurable.aestronglyMeasurable
    (b.diff_law hs ht j).aemeasurable.aestronglyMeasurable).trans ?_
  rw [hz,zero_mul]

open Berger (gaussFourth)

theorem Brownian.prod_bound (b : Brownian P ℱ B 1) (hs : 0 ≤ s) (ht : s ≤ t) (i j : Axes n) :
    MemLp (prodDiff B i j s t) 2 P ∧
    Var[prodDiff B i j s t; P] ≤ 2 * gaussFourth * (t-s)^2 := by
  let f (i : Axes n) (x : Ω) := ‖diff B i s t x‖^4
  have hi (i : Axes n) : Integrable (f i) P :=
    ((b.diff_law hs ht i).memLp (memLp_id_gaussianReal' _ (by simp : (↑(4:ℕ) : ENNReal) ≠ ⊤))).integrable_norm_pow (p := 4) (by decide)
  have he (i : Axes n) : (∫ x, f i x ∂P) = gaussFourth * (t-s)^2 := by
    refine ((b.diff_law hs ht i).integral_comp (f := fun y => ‖y‖^4) (by fun_prop)).trans ?_
    rw [Berger.gaussian_fourth,Real.coe_toNNReal _ (sub_nonneg.mpr ht)]
  have hm : AEStronglyMeasurable (prodDiff B i j s t) P :=
    ((b.diff_law hs ht i).aemeasurable.mul (b.diff_law hs ht j).aemeasurable).aestronglyMeasurable
  have h (x : Ω) : prodDiff B i j s t x ^ 2 ≤ (f i + f j) x := by
    simp only [prodDiff,Pi.add_apply,f,Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)]
    nlinarith [sq_nonneg ((diff B i s t x)^2 - (diff B j s t x)^2),
      sq_nonneg (diff B i s t x * diff B j s t x)]
  have hI : MemLp (prodDiff B i j s t) 2 P := by
    rw [memLp_two_iff_integrable_sq hm]
    refine ((hi i).add (hi j)).mono' (hm.pow 2) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact h x
  refine ⟨hI,(variance_le_expectation_sq hm).trans
    ((integral_mono hI.integrable_sq ((hi i).add (hi j)) h).trans_eq ?_)⟩
  rw [integral_add' (hi i) (hi j),he,he]
  ring

theorem Brownian.prod_indep (b : Brownian P ℱ B 1) (hs : 0 ≤ s) (ht : s ≤ t)
    (hu : t ≤ u) (hv : u ≤ v) (i j : Axes n) :
    IndepFun (prodDiff B i j s t) (prodDiff B i j u v) P := by
  let F (z : Axes n → ℝ) := z i * z j
  have hf : Measurable F := (measurable_pi_apply i).mul (measurable_pi_apply j)
  have h := (hs.trans ht).trans hu
  have K : IndepFun (delta B s t) (delta B u v) P := by
    have H := (Rotate.delta_meas b hs ht).mono (ℱ.mono (Real.toNNReal_mono hu)) le_rfl
    rw [indepFun_iff_map_prod_eq_prod_map_map (StrongRadial.delta_meas b hs ht).aemeasurable
      (StrongRadial.delta_meas b h hv).aemeasurable, Rotate.split b h hv H]
    have E := b.law h hv (A := univ) .univ
    rw [Measure.restrict_univ,measure_univ,one_smul] at E
    rw [E]
  exact K.comp hf hf

end FlagAreas.Driver
