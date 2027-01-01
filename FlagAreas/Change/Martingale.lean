module

public import FlagAreas.Change.Density
public import FlagAreas.Construction.Martingale

/-! Conservation of the positive likelihood on every past event. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Gaussian
open FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Patching
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Change

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t T : ℝ} {Y : ℝ → Ω → Coord n}
    {u x : Coord n} {B : Cov n} {E : Set Ω} {k : Index n}

def transformed (P : Measure Ω) (B : Cov n) (u x : Coord n) (Y : ℝ → Ω → Coord n)
    (E : Set Ω) (k : Index n) (t : ℝ) :=
  momentOn P Y (damping B u Y) u E k t * ↑(exp (exponent B u*t)) * (radialWeight u x : ℂ)⁻¹

variable [IsProbabilityMeasure P]

namespace Model

variable (p : Model P ℱ Y B u x)
include p

omit [IsProbabilityMeasure P] in
theorem transformed_eq (k : Index n) (ht : 0 ≤ t) (E : Set Ω) :
    transformed P B u x Y E k t =
      ∫ ω in E, (likelihood B u x Y t ω : ℂ) * ↑(power k (Y t ω)) ∂P := by
  rw [transformed,momentOn,← integral_mul_const,← integral_mul_const]
  exact integral_congr_ae (ae_restrict_of_ae ((p.basis_eq k ht).mono fun _ hw => hw.symm))

theorem transformed_cont (E : Set Ω) (k : Index n) (hs : 0 ≤ s) :
    ContinuousOn (transformed P B u x Y E k) (Ici s) :=
  ((p.moment_cont u E k hs).mul (show ContinuousOn
    (fun t => (↑(exp (exponent B u*t)):ℂ)) (Ici s) by fun_prop)).mul continuousOn_const

theorem transformed_deriv (hs : 0 ≤ s) (he : MeasurableSet[ℱ s.toNNReal] E)
    (ht : s < t) (k : Index n) :
    HasDerivAt (transformed P B u x Y E k)
      (rhs u 0 (transformed P B u x Y E) k t) t := by
  let M := momentOn P Y (damping B u Y) u E
  let d := exponent B u
  let a := (radialWeight u x : ℂ)⁻¹
  have hd := (((hasDerivAt_id' t).const_mul d).exp.ofReal_comp)
  convert! ((p.toTests.deriv hs he ht k).mul hd).mul_const a using 1
  unfold rhs transformed
  have e : (∑ i, M (lower k i) t * ↑(exp (d*t)) * a * ↑(Endpoint.gain u k i)) =
      (∑ i, M (lower k i) t * ↑(Endpoint.gain u k i)) * ↑(exp (d*t)) * a := by
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold M d a at e
  rw [e]
  unfold d a
  push_cast
  ring

theorem conserve (hs : 0 ≤ s) (ht : s ≤ t) (he : MeasurableSet[ℱ s.toNNReal] E) :
    (∫ ω in E, likelihood B u x Y t ω ∂P) = ∫ ω in E, likelihood B u x Y s ω ∂P := by
  have H := Berger.zero_deriv (p.transformed_cont E 0 hs) (fun v hv => by
    simpa [rhs,Endpoint.gain,degree,loss] using p.transformed_deriv hs he hv 0) ht
  rw [p.transformed_eq 0 (hs.trans ht),p.transformed_eq 0 hs] at H
  simpa [power,integral_complex_ofReal] using H

theorem martingale : Martingale (fun t : ℝ≥0 => likelihood B u x Y t) ℱ P := by
  apply Construction.Fair.martingale (M := likelihood B u x Y)
  constructor
  · intro t
    have H := p.obs_likelihood t t.val_nonneg
    rw [Real.toNNReal_coe] at H
    exact H.stronglyMeasurable
  · exact fun t => p.integrable_likelihood t.val_nonneg
  intro s t hst A ha
  have HA : MeasurableSet[ℱ (s:ℝ).toNNReal] A := by rw [Real.toNNReal_coe];exact ha
  exact (p.conserve s.val_nonneg (show (s:ℝ) ≤ t from hst) HA).symm

theorem mean (ht : 0 ≤ t) : (∫ ω, likelihood B u x Y t ω ∂P) = 1 := by
  have hu : MeasurableSet[ℱ (0:ℝ).toNNReal] univ := by let _ := ℱ (0:ℝ).toNNReal;exact .univ
  have H := p.conserve le_rfl ht hu
  rw [Measure.restrict_univ,integral_congr_ae p.at_zero] at H
  simpa using H

end Model

end FlagAreas.Change
