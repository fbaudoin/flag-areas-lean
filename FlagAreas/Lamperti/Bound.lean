module

public import FlagAreas.Lamperti.Sample
public import FlagAreas.Lamperti.Envelope

/-! Compact-time domination of the compensated matrix coefficients. -/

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

omit m in
theorem integral_bound {f : ℝ → ℂ} {C : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, ‖f s‖ ≤ C) :
    ‖∫ s in (0:ℝ)..t, f s‖ ≤ C * t := by
  simpa only [sub_zero,abs_of_nonneg ht] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (f := f) (C := C)
      (by rw [uIoc_of_le ht];exact fun s hs => h s (Ioc_subset_Icc_self hs))

omit [IsProbabilityMeasure P] in
theorem Dominated.corrected {F D : ℝ → Ω → ℂ}
    (hf : Dominated P F) (hd : Dominated P D) :
    Dominated P (corrected F D) := by
  intro T ht
  obtain ⟨A,hA,h₁⟩ := hf T ht
  obtain ⟨C,hC,h₂⟩ := hd T ht
  refine ⟨_,hA.add (hC.mul_const T),?_⟩
  filter_upwards [h₁,h₂] with w hw hw' s hs
  refine (norm_sub_le _ _).trans (add_le_add (hw s hs) ?_)
  exact (integral_bound hs.1 (fun u hu => hw' u (Icc_subset_Icc_right hs.2 hu))).trans
    (mul_le_mul_of_nonneg_left hs.2 ((norm_nonneg _).trans (hw' s hs)))

theorem dominated (hn : 2 ≤ n) (p : Round P ℱ X G z) (h : Driver Q B)
    (r : ℝ) (L : Form n) (i j : ℕ) :
    Dominated (P.prod Q) (corrected (value B r G L i j) (drift B r G L i j)) := by
  apply Dominated.corrected
  · intro T ht
    obtain ⟨C,hC⟩ := sphere_compact.exists_bound_of_continuousOn
      (test_smooth L i j).continuous.continuousOn
    obtain ⟨D,hD,H⟩ := radial_envelope h r (speed_pos hn) (i+j) ht
    refine ⟨_,(hD.comp_snd P).const_mul C,?_⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae p.paths,
      Measure.quasiMeasurePreserving_snd.ae H] with w hw hw' s hs
    rw [value_eq,norm_mul,power,Complex.norm_real,radius,Real.norm_of_nonneg (pow_nonneg (exp_pos _).le _)]
    have hc := hC _ (hw.1.2.1 s).1
    exact mul_le_mul hc (hw' s hs) (pow_nonneg (exp_pos _).le _) ((norm_nonneg _).trans hc)
  intro T ht
  obtain ⟨C,hC⟩ := sphere_compact.exists_bound_of_continuousOn
    (test_smooth L (i-1) (j-1)).continuous.continuousOn
  obtain ⟨D,hD,H⟩ := radial_envelope h r (speed_pos hn) (i+j) ht
  refine ⟨_,(hD.comp_snd P).const_mul (‖source L i j‖ * C),?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae p.paths,
    Measure.quasiMeasurePreserving_snd.ae H] with w hw hw' s hs
  rw [drift_eq,norm_mul,norm_mul,power,Complex.norm_real,radius,
    Real.norm_of_nonneg (pow_nonneg (exp_pos _).le _),← mul_assoc]
  have hc := mul_le_mul_of_nonneg_left (hC _ (hw.1.2.1 s).1) (norm_nonneg (source L i j))
  exact mul_le_mul hc (hw' s hs) (pow_nonneg (exp_pos _).le _)
    ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hc)

end FlagAreas.Lamperti
