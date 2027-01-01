module

public import FlagAreas.Lamperti.Rectangle

/-! Space-time integrability, including unbounded powers of the radius. -/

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

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Row n} {U : Set Ω} {V : Set Γ}
    {L : Form n} {i j : ℕ}

variable (p : Round P ℱ X G z) (h : Driver Q B)

omit [IsProbabilityMeasure Q] in
include h in
theorem radius_obs (r a s : ℝ) : Measurable (radius B r a s) :=
  continuous_exp.measurable.comp ((measurable_const.add (h.obs _)).add measurable_const)

include h in
theorem radius_integrable (r a : ℝ) (d : ℕ) (ht : 0 ≤ t) :
    Integrable (fun u : ℝ × (Ω × Γ) => radius B r a u.1 u.2.2 ^ d)
      ((volume.restrict (Ioc 0 t)).prod (P.prod Q)) := by
  have hm : Measurable (fun u : ℝ × (Ω × Γ) => radius B r a u.1 u.2.2 ^ d) :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun s (w : Ω × Γ) => radius B r a s w.2 ^ d)
      (fun w => (h.radius_cont _ _ _).pow d)
      (fun s => ((radius_obs h r a s).comp measurable_snd).pow_const _)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨.of_forall fun s => (radius_int h r a d s).comp_snd P,?_⟩
  have hc : Continuous (fun s => exp (d*log r + rate a d * s)) := by fun_prop
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
    (hc.intervalIntegrable 0 t) |>.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have he (y : Γ) : ‖radius B r a s y ^ d‖ = radius B r a s y ^ d :=
    Real.norm_of_nonneg (pow_nonneg (exp_pos _).le _)
  simp_rw [he]
  rw [← radius_mean h r a d hs.1.le,integral_prod _
    ((radius_int h r a d s).comp_snd P)]
  simp

omit m [IsProbabilityMeasure Q] in
include h in
theorem point_cont (r : ℝ) (G : Ω → Pinned.Path n) (w : Ω × Γ) :
    Continuous (fun s => point B r G s w) :=
  (h.radius_cont _ _ _).smul (G w.1).continuous.fst

omit [IsProbabilityMeasure Q] in
include h in
theorem point_meas (r : ℝ) (hg : Measurable G) (s : ℝ) : Measurable (point B r G s) :=
  ((radius_obs h r (Euclidean.speed n) s).comp measurable_snd).smul
    (((ContinuousMap.measurable_eval s).comp (hg.comp measurable_fst)).fst)

include p h in
theorem value_int (r : ℝ) (L : Form n) (i j : ℕ) (s : ℝ) :
    Integrable (value B r G L i j s) (P.prod Q) := by
  obtain ⟨C,hC⟩ := sphere_compact.exists_bound_of_continuousOn
    (test_smooth L i j).continuous.continuousOn
  refine (((radius_int h r (Euclidean.speed n) (i+j) s).comp_snd P).const_mul C).mono'
    ((test_smooth L i j).continuous.measurable.comp (point_meas h r p.meas s)).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae p.paths] with w hw
  change ‖value B r G L i j s w‖ ≤ _
  rw [value_eq,norm_mul,power,Complex.norm_real,radius,Real.norm_of_nonneg (pow_nonneg (exp_pos _).le _)]
  exact mul_le_mul_of_nonneg_right (hC _ (hw.1.2.1 s).1) (pow_nonneg (exp_pos _).le _)

include h in
omit m [IsProbabilityMeasure Q] in
theorem drift_cont (r : ℝ) (G : Ω → Pinned.Path n) (L : Form n) (i j : ℕ) (w : Ω × Γ) :
    Continuous (fun s => drift B r G L i j s w) :=
  (continuous_const.mul ((test_smooth L (i-1) (j-1)).continuous.comp (point_cont h r G w))).mul
    (((h.radius_cont _ _ _).pow 2).ofReal)

include p h in
theorem drift_int (r : ℝ) (L : Form n) (i j : ℕ) (ht : 0 ≤ t) :
    Integrable (Function.uncurry (drift B r G L i j))
      ((volume.restrict (Ioc 0 t)).prod (P.prod Q)) := by
  obtain ⟨C,hC⟩ := sphere_compact.exists_bound_of_continuousOn
    (test_smooth L (i-1) (j-1)).continuous.continuousOn
  have hm (s) : Measurable (drift B r G L i j s) :=
    (measurable_const.mul ((test_smooth L _ _).continuous.measurable.comp
      (point_meas h r p.meas s))).mul
        (((radius_obs h _ _ s).comp measurable_snd).pow_const 2).complex_ofReal
  refine ((radius_integrable (P := P) h r (Euclidean.speed n) (i+j) ht).const_mul
    (‖source L i j‖ * C)).mono'
    (measurable_uncurry_of_continuous_of_measurable (fun w => drift_cont h r G L i j w)
      hm).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_fst.ae p.paths)] with u hu
  rw [Function.uncurry_apply_pair,drift_eq,norm_mul,norm_mul,power,Complex.norm_real,radius,
    Real.norm_of_nonneg (pow_nonneg (exp_pos _).le _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC _ (hu.1.2.1 _).1)
    (norm_nonneg _)) (pow_nonneg (exp_pos _).le _)

end FlagAreas.Lamperti
