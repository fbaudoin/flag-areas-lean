module

public import FlagAreas.Endpoint.Probability
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Conditional Fourier transform in Radon–Nikodym form. -/

open Filter Topology MeasureTheory Set Complex

@[expose] public noncomputable section

namespace FlagAreas.Endpoint

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Coord n} {Z : Ω → ℂ}
    {Q : Measure (Coord n)} [IsFiniteMeasure Q]

abbrev given (X : Ω → Coord n) := MeasurableSpace.comap X inferInstance

def density (Q R : Measure (Coord n)) (y : Coord n) := (Q.rnDeriv R y).toReal

theorem conditional_density (hm : Measurable X) (hz : Integrable Z P) (hq : Q ≪ P.map X)
    (he : ∀ s : Set (Coord n), MeasurableSet s →
      (∫ ω in X ⁻¹' s, Z ω ∂P) = ↑(Q.real s)) :
    P[Z | given X] =ᵐ[P] fun ω => ↑(density Q (P.map X) (X ω)) := by
  have hd : Measurable (density Q (P.map X)) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hi : Integrable (density Q (P.map X)) (P.map X) :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top Q univ))
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm.comap_le hz
    (fun s _ _ => ((hi.comp_measurable hm).ofReal (𝕜 := ℂ)).integrableOn) ?_ ?_
  · rintro _ ⟨s,hs,rfl⟩ _
    rw [he s hs,integral_complex_ofReal,← setIntegral_map hs hd.aestronglyMeasurable
      hm.aemeasurable]
    exact congrArg Complex.ofReal (Measure.setIntegral_toReal_rnDeriv hq s)
  · have hc : Measurable[given X] X := Measurable.of_comap_le le_rfl
    exact (continuous_ofReal.measurable.comp (hd.comp hc)).aestronglyMeasurable

def radialWeight (u y : Coord n) := ∏ j, y j ^ (|u j| / 2)

def phase (u : Coord n) (a : State n) := cexp (↑(∑ j, a j * u j) * I)

variable {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n} {x : Coord n} {a : State n}
    {b t : ℝ} {u : Coord n}

theorem conditional_tilt (p : InteriorPaths P Y A) (ht : 0 ≤ t) :
    P[tilt Y A u x a b t | given (Y t)] =ᵐ[P] fun ω =>
      ↑(radialWeight u (Y t ω)) * (factor u x a b t *
        P[fun v => phase u (A t v) | given (Y t)] ω) := by
  let F (ω : Ω) := phase u (A t ω)
  let W (ω : Ω) := radialWeight u (Y t ω)
  let c := factor u x a b t
  have hf : Integrable F P := by
    refine (integrable_const (1:ℝ)).mono' ?_ (.of_forall fun ω => ?_)
    · have ha := p.angle t
      unfold F phase
      fun_prop
    · exact (norm_exp_ofReal_mul_I _).le
  have hw : Measurable[given (Y t)] W := by
    have hy : Measurable[given (Y t)] (Y t) := Measurable.of_comap_le le_rfl
    unfold W radialWeight
    fun_prop
  have he : tilt Y A u x a b t =ᵐ[P] W • (c • F) := by
    filter_upwards [p.paths] with ω h
    rw [tilt,mode_eq _ _ _ (fun j => (h.2.2 t ht j).1)]
    change _ = ↑(radialWeight u (Y t ω)) * (factor u x a b t * phase u (A t ω))
    unfold radialWeight phase
    ring
  have h := condExp_smul_of_aestronglyMeasurable_left hw.aestronglyMeasurable
    ((tilt_integrable p ht).congr he) (hf.smul c)
  apply (condExp_congr_ae (m := given (Y t)) he).trans
  apply h.trans
  filter_upwards [condExp_smul (μ := P) c F (given (Y t))] with ω hω
  change W ω • P[c • F | given (Y t)] ω = _
  rw [hω]
  rfl


def transform (u x : Coord n) (a : State n) (b t : ℝ)
    (Q R : Measure (Coord n)) (y : Coord n) : ℂ :=
  mode u x a * ↑(Real.exp (-b*t)) * ↑(density Q R y / radialWeight u y)

theorem conditional_transform (p : InteriorPaths P Y A) (ht : 0 ≤ t)
    (hq : Q ≪ P.map (Y t)) (he : ∀ s : Set (Coord n), MeasurableSet s →
      (∫ ω in Y t ⁻¹' s, tilt Y A u x a b t ω ∂P) = ↑(Q.real s)) :
    P[fun ω => phase u (A t ω) | given (Y t)] =ᵐ[P]
      fun ω => transform u x a b t Q (P.map (Y t)) (Y t ω) := by
  have H := conditional_density (Measurable.of_eval (p.radial t)) (tilt_integrable p ht) hq he
  filter_upwards [p.paths,(conditional_tilt p ht).symm.trans H] with ω hw h
  have hr : (radialWeight u (Y t ω) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Finset.prod_pos fun i _ =>
      Real.rpow_pos_of_pos (hw.2.2 t ht i).1 _).ne'
  have hm : mode u x a ≠ 0 := Complex.exp_ne_zero _
  have hb : (Real.exp (b*t) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  rw [transform,ofReal_div,← h,neg_mul,Real.exp_neg,ofReal_inv,factor]
  field_simp


theorem weighted_integral (hm : Measurable X) (hz : Integrable Z P) (hq : Q ≪ P.map X)
    (he : ∀ s : Set (Coord n), MeasurableSet s →
      (∫ ω in X ⁻¹' s, Z ω ∂P) = ↑(Q.real s))
    {f : Coord n → ℝ} (hf : Measurable f) (hi : Integrable ((f ∘ X) • Z) P) :
    weighted P X Z f = ↑(∫ y, f y ∂Q) := by
  have hc : Measurable[given X] X := Measurable.of_comap_le le_rfl
  have H := condExp_smul_of_aestronglyMeasurable_left
    (hf.comp hc).aestronglyMeasurable hi hz
  have hd : Measurable (density Q (P.map X)) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  calc
    _ = ∫ ω, ((f ∘ X) • Z) ω ∂P := by
      exact integral_congr_ae (.of_forall fun ω => mul_comm _ _)
    _ = ∫ ω, P[(f ∘ X) • Z | given X] ω ∂P := (integral_condExp hm.comap_le).symm
    _ = ∫ ω, ↑(density Q (P.map X) (X ω) * f (X ω)) ∂P := by
      apply integral_congr_ae
      filter_upwards [H,conditional_density hm hz hq he] with ω h h'
      rw [h]
      change (f (X ω) : ℂ) * P[Z | given X] ω = _
      rw [h',ofReal_mul,mul_comm]
    _ = _ := by
      have hdf : Measurable (fun y => density Q (P.map X) y * f y) := hd.mul hf
      rw [integral_complex_ofReal,← integral_map hm.aemeasurable hdf.aestronglyMeasurable]
      have : Q.HaveLebesgueDecomposition (P.map X) := Measure.haveLebesgueDecomposition_of_finiteMeasure
      exact congrArg Complex.ofReal (integral_toReal_rnDeriv_mul (f := f) hq)

end FlagAreas.Endpoint
