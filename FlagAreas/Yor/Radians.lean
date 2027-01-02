module

public import FlagAreas.Yor.Conditional

/-! Conversion from conditional angular densities in radians to a joint law in turns. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Yor

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge Spectral

open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Ω → Lift n} {f : Lift n → ℝ≥0∞}

variable {X : Ω → Coord n} {Y : Ω → State n} {U : Coord n → ℝ≥0∞}
    {V : Coord n → State n → ℝ≥0∞}


@[simp] theorem radians_revolutions (v : State n) : radians (revolutions v) = v := by
  ext i
  simp [radians,revolutions,smul_eq_mul,← mul_assoc,Real.pi_ne_zero]

theorem rad_meas (n : ℕ) : Measurable (radians (n := n)) := by
  unfold radians
  fun_prop

def factor (n : ℕ) := ENNReal.ofReal ((2*π)^n)

theorem scale (n : ℕ) :
    (volume : Measure (State n)).map revolutions =
      factor n • (volume : Measure (Coord n)) := by
  let e := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have he : revolutions (n := n) = ((2*π : ℝ)⁻¹ • ·) ∘
      (fun x : State n => (x : Coord n)) := rfl
  have H : MeasurePreserving (fun x : State n => (x : Coord n)) volume volume := e
  rw [he,← Measure.map_map (show Measurable (fun x : Coord n => (2*π : ℝ)⁻¹ • x) by fun_prop) H.measurable,
    H.map_eq,Measure.map_addHaar_smul _ (by positivity)]
  simp [factor,← inv_pow]

def joint (U : Coord n → ℝ≥0∞) (V : Coord n → State n → ℝ≥0∞) (a : Lift n) :=
  factor n * (U a.1 * V a.1 (radians a.2))

theorem joint_meas (hu : Measurable U) (hv : Measurable (Function.uncurry V)) :
    Measurable (joint U V) :=
  measurable_const.mul ((hu.comp measurable_fst).mul
    (hv.comp (measurable_fst.prodMk ((rad_meas n).comp measurable_snd))))

variable [IsProbabilityMeasure P]

theorem convert_law (ref : Reference μ) (hn : 0 < n)
    (hx : Measurable X) (hy : Measurable Y)
    (hu : Measurable U) (hv : Measurable (Function.uncurry V))
    (hr : P.map X = (law 0 μ).withDensity U)
    (hc : ∀ᵐ x ∂P.map X, condDistrib Y X P x = volume.withDensity (V x)) :
    P.map (fun ω => (X ω,revolutions (Y ω))) =
      ((law 0 μ).prod volume).withDensity (joint U V) := by
  have := ref.probability 0 hn
  ext A hA
  let g (ω : Ω) := (X ω,Y ω)
  let F : Coord n × State n → Lift n := Prod.map id revolutions
  have hF : Measurable F := measurable_fst.prodMk ((revolutions_cont n).measurable.comp measurable_snd)
  have he : (fun ω => (X ω,revolutions (Y ω))) = F ∘ g := rfl
  have hg : Measurable g := hx.prodMk hy
  rw [he,← Measure.map_map hF hg,Measure.map_apply hF hA]
  have H : P.map g = (P.map X) ⊗ₘ condDistrib Y X P :=
    (compProd_map_condDistrib hx.aemeasurable hy.aemeasurable).symm
  rw [H,Measure.compProd_apply (hF hA),withDensity_apply _ hA,
    ← lintegral_indicator hA,lintegral_prod _ ((joint_meas hu hv).indicator hA).aemeasurable]
  let B (a : Coord n × State n) := (F ⁻¹' A).indicator (Function.uncurry V) a
  have hB : Measurable B := hv.indicator (hF hA)
  have heq : (fun a => condDistrib Y X P a (Prod.mk a ⁻¹' F ⁻¹' A)) =ᵐ[P.map X]
      fun a => ∫⁻ y, B (a,y) := by
    filter_upwards [hc] with a ha
    have hs : MeasurableSet (Prod.mk a ⁻¹' F ⁻¹' A) := (measurable_const.prodMk measurable_id) (hF hA)
    rw [ha,withDensity_apply _ hs,← lintegral_indicator hs]
    rfl
  rw [lintegral_congr_ae heq,hr,lintegral_withDensity_eq_lintegral_mul _ hu
    hB.lintegral_prod_right']
  apply lintegral_congr
  intro x
  let J (v : Coord n) := B (x,radians v)
  have hJ : Measurable J := hB.comp (measurable_const.prodMk (rad_meas n))
  have hj : (∫⁻ y, B (x,y)) = factor n * ∫⁻ v, J v := by
    change _ = factor n • ∫⁻ v, J v
    rw [← lintegral_smul_measure,← scale,lintegral_map hJ (revolutions_cont n).measurable]
    simp only [J,radians_revolutions]
  rw [Pi.mul_apply,hj,← mul_assoc,← lintegral_const_mul _ hJ]
  apply lintegral_congr
  intro v
  by_cases hv' : (x,v) ∈ A
  · simp [J,B,F,hv',joint,mul_assoc,mul_left_comm]
  simp [J,B,F,hv']

end FlagAreas.Yor
