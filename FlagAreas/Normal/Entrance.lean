module

public import FlagAreas.Normal.Restart
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! A logarithmic barrier excludes mass on the boundary at positive times. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable [IsProbabilityMeasure P] {δ s t : ℝ} {j : Fin n}

def mass (r j : Fin n) (W : FullFlag n) := W.weights r j

def force (r j : Fin n) (δ : ℝ) (W : FullFlag n) :=
  radialGenerator (n-1 : ℝ) (barrier δ) (mass r j W)

theorem mass_box (r j : Fin n) (W : FullFlag n) : mass r j W ∈ Icc (0:ℝ) 1 := by
  obtain ⟨V,rfl⟩ := flag_surjective W
  rw [mass,flag_weights]
  exact weights_mem _ _ _

theorem force_cont (r j : Fin n) (hd : 0 < δ) : Continuous (force r j δ) := by
  have H : Continuous (mass r j) := weight_cont _ _
  have hp (W : FullFlag n) := add_pos_of_pos_of_nonneg hd (mass_box r j W).1
  unfold force
  simp_rw [fun W => barrier_generator (n-1) (hp W)]
  exact continuous_const.mul (((continuous_const.mul H).div (continuous_const.add H)
    (fun W => (hp W).ne')).sub ((continuous_const.mul (continuous_const.sub H)).div
      ((continuous_const.add H).pow 2) fun W => pow_ne_zero 2 (hp W).ne'))

theorem log_cont (r j : Fin n) (hd : 0 < δ) : Continuous (barrier δ ∘ mass r j) :=
  ((continuous_const.add (weight_cont r j)).log
    (fun W => (add_pos_of_pos_of_nonneg hd (mass_box r j W).1).ne')).neg

theorem Diffusion.test_int (p : Diffusion P ℱ X) {f : FullFlag n → ℝ} (hf : Continuous f)
    (hs : 0 ≤ s) : Integrable (fun x => f (X s x)) P := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' (hf.measurable.comp (p.observed hs)).aestronglyMeasurable
    (.of_forall fun _ => hC _ trivial)

theorem Diffusion.log_test (p : Diffusion P ℱ X) (r j : Fin n) (hd : 0 < δ) :
    BoundedTest P (fun t x => barrier δ (mass r j (X t x)))
      (fun t x => force r j δ (X t x)) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (log_cont r j hd).continuousOn
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn (force_cont r j hd).continuousOn
  refine ⟨fun _ ht => (p.test_int (log_cont r j hd) ht).aestronglyMeasurable,
    fun _ ht => (p.test_int (force_cont r j hd) ht).aestronglyMeasurable,
    p.paths.mono fun _ hx => (force_cont r j hd).comp_continuousOn hx,
    max (max C D) 0,le_max_right _ _,.of_forall fun x t _ => ?_⟩
  exact ⟨(hC _ trivial).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (hD _ trivial).trans ((le_max_right _ _).trans (le_max_left _ _))⟩

def zeroSet (X : ℝ → Ω → FullFlag n) (r j : Fin n) (t : ℝ) :=
  {x | mass r j (X t x) = 0}

theorem Diffusion.force_bound (p : Diffusion P ℱ X) (r j : Fin n) (hd : 0 < δ)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    δ * (∫ x, force r j δ (X s x) ∂P) + 2 * P.real (zeroSet X r j t) ≤ δ * (2*(n-1 : ℝ)) := by
  let A := zeroSet X r j t
  have ha : MeasurableSet A := measurableSet_eq_fun
    ((weight_cont r j).measurable.comp (p.observed (hs.trans ht))) measurable_const
  have hn : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast r.pos)
  have hi := (p.test_int (force_cont r j hd) hs).const_mul δ
  have hj := (integrable_const (μ := P) (2:ℝ)).indicator ha
  have H := integral_mono_ae (hi.add hj) (integrable_const (δ * (2*(n-1 : ℝ)))) (by
    filter_upwards [p.no_return ⟨s,hs⟩ r j] with x hx
    simp only [Pi.add_apply,force]
    by_cases hw : x ∈ A
    · have hzero : mass r j (X s x) = 0 := by
        by_contra hne
        exact (hx (lt_of_le_of_ne (mass_box r j _).1 (Ne.symm hne)) t ht).ne' hw
      rw [indicator_of_mem hw,hzero,barrier_generator _ (by simpa using hd)]
      have E : δ * (2 * (((n:ℝ)-1) * 0 / (δ + 0) - δ * (1-0) / (δ+0)^2)) + 2 = 0 := by
        field_simp
        ring
      rw [E]
      positivity
    rw [indicator_of_notMem hw,add_zero]
    exact mul_le_mul_of_nonneg_left (barrier_drift_le hn hd (mass_box r j _)) hd.le)
  rw [integral_add' hi hj,integral_const_mul,integral_indicator ha,setIntegral_const,
    smul_eq_mul,mul_comm (P.real A),integral_const,probReal_univ,one_smul] at H
  exact H

theorem Diffusion.log_slope (p : Diffusion P ℱ X) (r j : Fin n) (hd : 0 < δ) (ht : 0 < t) :
    ∃ s ∈ Ioo 0 t, (∫ x, force r j δ (X s x) ∂P) =
      ((∫ x, barrier δ (mass r j (X t x)) ∂P) -
        (∫ x, barrier δ (mass r j (X 0 x)) ∂P)) / t := by
  let f (s : ℝ) := ∫ x, barrier δ (mass r j (X s x)) ∂P
  let g (s : ℝ) := ∫ x, force r j δ (X s x) ∂P
  have H (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt f (g s) (Ici 0) s :=
    (p.problem.barrier r j δ hd).dynkin (p.log_test r j hd) s hs
  have hc : ContinuousOn f (Icc 0 t) := fun s hs =>
    (H s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  simpa only [sub_zero] using exists_hasDerivAt_eq_slope f g ht hc
    (fun s hs => (H s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))

theorem Diffusion.zero_estimate (p : Diffusion P ℱ X) (r j : Fin n)
    (hd : δ ∈ Ioc (0:ℝ) 1) (ht : 0 < t) :
    2 * t * P.real (zeroSet X r j t) ≤ δ * (2*(n-1 : ℝ)*t + 1) - δ * Real.log δ := by
  obtain ⟨s,hs,H⟩ := p.log_slope r j hd.1 ht
  have K := p.force_bound r j hd.1 hs.1.le hs.2.le
  rw [H,← mul_div_assoc,div_add' _ _ _ ht.ne',div_le_iff₀ ht] at K
  have lo : -1 ≤ ∫ x, barrier δ (mass r j (X t x)) ∂P := by
    have L := integral_mono (integrable_const (-1:ℝ)) (p.test_int (log_cont r j hd.1) ht.le)
      (fun x => by
        obtain ⟨h₁,h₂⟩ := mass_box r j (X t x)
        simp only [Function.comp_apply,barrier]
        linarith [Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg hd.1 h₁),hd.2])
    simpa only [integral_const,probReal_univ,one_smul] using! L
  have up : (∫ x, barrier δ (mass r j (X 0 x)) ∂P) ≤ -Real.log δ := by
    have L := integral_mono (p.test_int (log_cont r j hd.1) le_rfl)
      (integrable_const (-Real.log δ)) (fun x =>
        neg_le_neg (Real.log_le_log hd.1 (le_add_of_nonneg_right (mass_box r j (X 0 x)).1)))
    simpa only [integral_const,probReal_univ,one_smul] using! L
  linarith [mul_le_mul_of_nonneg_left lo hd.1.le,mul_le_mul_of_nonneg_left up hd.1.le]

theorem Diffusion.positive (p : Diffusion P ℱ X) (r j : Fin n) (ht : 0 < t) :
    ∀ᵐ x ∂P, 0 < mass r j (X t x) := by
  have H : 2 * t * P.real (zeroSet X r j t) ≤ 0 := by
    let f (δ : ℝ) := δ * (2*(n-1 : ℝ)*t + 1) - δ * Real.log δ
    have hc : Continuous f := (continuous_id.mul continuous_const).sub Real.continuous_mul_log
    have L : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      simpa [f] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    apply ge_of_tendsto L
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with δ hd
    exact p.zero_estimate r j hd ht
  have hzero := (measureReal_eq_zero_iff (measure_ne_top P (zeroSet X r j t))).mp
    (le_antisymm (nonpos_of_mul_nonpos_right H (by positivity)) measureReal_nonneg)
  have he : ∀ᵐ x ∂P, mass r j (X t x) ≠ 0 := by simpa [ae_iff,zeroSet] using hzero
  exact he.mono fun _ hx => lt_of_le_of_ne (mass_box r j _).1 (Ne.symm hx)

/-- Even from a flag on the chart boundary, every pivot is positive at all
strictly positive times, simultaneously almost surely. -/
theorem Diffusion.entrance (p : Diffusion P ℱ X) :
    ∀ᵐ x ∂P, ∀ t, 0 < t → ∀ r, X t x ∈ interior r := by
  let a (k : ℕ) : ℝ≥0 := ⟨1 / ((k:ℝ)+1),by positivity⟩
  have H (k : ℕ) (r : Fin n) : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → after (a k) X t x ∈ interior r := by
    apply (p.restart (a k)).random_nonexit
    have H := ae_all_iff.mpr (fun j => p.positive r j (t := (a k : ℝ))
      (show 0 < 1 / ((k:ℝ)+1) by positivity))
    simpa only [after,add_zero,interior,mem_ofPred_eq,mass] using H
  filter_upwards [ae_all_iff.mpr fun k => ae_all_iff.mpr (H k)] with x hx t ht r
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt ht
  have hle : (a k:ℝ) ≤ t := hk.le
  simpa only [after,add_sub_cancel] using hx k r (t-a k) (sub_nonneg.mpr hle)

theorem Diffusion.affine_after (p : Diffusion P ℱ X) (r : Fin n) (s : ℝ≥0) (hs : 0 < s) :
    FlagDiffusion P (later ℱ s) r (after s X) := by
  apply (p.restart s).random_affine
  filter_upwards [p.entrance] with x hx
  simpa only [after,add_zero] using hx s hs r

end FlagAreas.Normal
