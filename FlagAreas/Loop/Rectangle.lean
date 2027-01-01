module

public import FlagAreas.Period.Pointwise

/-! The lifted endpoint law on radial and angular rectangles. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Loop

open FlagAreas.Period ProbabilityTheory

variable {n : ℕ} {x y v : Coord n} {b t ε : ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Coord n} {Z : Ω → State n} {F : State n → Coord n → ℂ}
    {Q : ℝ → ProbabilityMeasure (Coord n)} {μ : Measure (Coord n)}

def revolutions (z : State n) : Coord n := (2*π : ℝ)⁻¹ • (z : Coord n)

theorem revolutions_cont (n : ℕ) : Continuous (revolutions (n := n)) :=
  (continuous_const (y := (2*π : ℝ)⁻¹)).smul (coords_cont n)

@[simp] theorem revolutions_radians (v : Coord n) : revolutions (radians v) = v := by
  ext i
  simp [revolutions,radians,smul_eq_mul,← mul_assoc,Real.pi_ne_zero]

theorem angle_probability (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (hy : inside y) {S : Set (Coord n)} (hs : MeasurableSet S) :
    transition 0 x y t * (Bridge.measure b t x y).real (revolutions ⁻¹' S) =
      ∫ v in S, turns b t x y v := by
  let f (z : State n) := (revolutions ⁻¹' S).indicator (Bridge.pdf b t x y) z
  have he (v : Coord n) : S.indicator (turns b t x y) v =
      (2*π)^n * transition 0 x y t * f (radians v) := by
    by_cases h : v ∈ S <;> simp [h,turns,f,Set.indicator]
  obtain ⟨hp,_,hg⟩ := density_law hn hx hy ht hb
  have hc : Continuous (Bridge.pdf b t x y) := Inversion.inverse_cont (Bridge.integrable hn hx hy ht hb)
  have he' : (Bridge.measure b t x y).real (revolutions ⁻¹' S) = ∫ z, f z := by
    rw [← setIntegral_one_eq_measureReal,Bridge.measure,
      ← integral_indicator ((revolutions_cont n).measurable hs),
      integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : revolutions z ∈ S <;> simp [h,f,Set.indicator,ENNReal.toReal_ofReal (hg z)]
  rw [← integral_indicator hs]
  simp_rw [he,integral_const_mul,radians_integral,he',smul_eq_mul]
  field_simp

theorem conditional_angle (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hx : inside x)
    (H : Winding.Exact b t x Q F) (p : Winding.Estimate P X Z F b t)
    {S : Set (Coord n)} (hs : MeasurableSet S) :
    ∀ᵐ y ∂P.map X, transition 0 x y t * (condDistrib Z X P y).real (revolutions ⁻¹' S) =
      ∫ v in S, turns b t x y v := by
  have hn' : 0 < n := by omega
  have hm : Measurable (fun y : Coord n =>
      transition 0 x y t * (condDistrib Z X P y).real (revolutions ⁻¹' S)) :=
    ((trans_meas hn' _ _).comp (measurable_const.prodMk measurable_id)).mul
      (Kernel.measurable_coe _ ((revolutions_cont n).measurable hs)).ennreal_toReal
  have hg : Measurable (fun y => ∫ v in S, turns b t x y v) :=
    (turns_meas hn' b t measurable_const measurable_fst measurable_snd).stronglyMeasurable.integral_prod_right'.measurable
  apply (ae_map_iff p.radial.aemeasurable (measurableSet_eq_fun hm hg)).mpr
  filter_upwards [p.density hb ht,p.interior] with ω h hi
  have he : Winding.pdf F (X ω) = Bridge.pdf b t x (X ω) := by
    unfold Winding.pdf Bridge.pdf
    rw [show (fun u => F u (X ω)) = phi b t x (X ω) from funext (exact_phi H hn hx hi ht)]
  rw [h.1,he]
  exact angle_probability hn hb ht hx hi hs

theorem rectangle (ref : Reference μ) (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hx : inside x)
    (H : Winding.Exact b t x Q F) (p : Winding.Estimate P X Z F b t)
    (hQ : (Q t : Measure _) = P.map X) {S D : Set (Coord n)}
    (hs : MeasurableSet S) (hd : MeasurableSet D) :
    P.real (X ⁻¹' D ∩ (revolutions ∘ Z) ⁻¹' S) =
      ∫ y in D, ∫ v in S, turns b t x y v ∂volume ∂law 0 μ := by
  have hn' : 0 < n := by omega
  let A := revolutions ⁻¹' S
  have ha : MeasurableSet A := (revolutions_cont n).measurable hs
  let g (y : Coord n) := (condDistrib Z X P y).real A
  have hm : Measurable g := (Kernel.measurable_coe _ ha).ennreal_toReal
  have he : P.real (X ⁻¹' D ∩ (revolutions ∘ Z) ⁻¹' S) = ∫ y in D, g y ∂(Q t : Measure _) := by
    rw [hQ,Measure.restrict_map p.radial hd,integral_map p.radial.aemeasurable hm.aestronglyMeasurable]
    change P.real (X ⁻¹' D ∩ Z ⁻¹' A) = _
    rw [measureReal_def,← setLIntegral_preimage_condDistrib p.radial p.angle.aemeasurable ha hd]
    exact (integral_toReal ((Kernel.measurable_coe (condDistrib Z X P) ha).comp p.radial).aemeasurable
      (.of_forall fun _ => measure_lt_top _ _)).symm
  have he' := conditional_angle hn hb ht hx H p hs
  rw [← hQ,q_density ref H.1 hn' hx.simplex ht] at he'
  have ha' : ∀ᵐ y ∂law 0 μ, transition 0 x y t * g y = ∫ v in S, turns b t x y v := by
    filter_upwards [ref.law_inside 0,
      (ae_withDensity_iff (q_meas H.1 hn' hx.simplex ht).ennreal_ofReal).mp he'] with y hy hh
    exact hh (ENNReal.ofReal_pos.mpr (q_pos H.1 hn' hx.simplex ht hy.simplex)).ne'
  rw [he,← integral_indicator hd,integrate ref H.1 hn' hx.simplex ht,← integral_indicator hd]
  apply integral_congr_ae
  filter_upwards [ha'] with y hy
  by_cases h : y ∈ D <;> simp [h,hy]

end FlagAreas.Loop
