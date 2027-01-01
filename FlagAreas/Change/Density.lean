module

public import FlagAreas.Gaussian.Law
public import FlagAreas.Simplex.Measure

/-! The positive radial change of measure in §4.3. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Gaussian
open FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Patching
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Change

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t T : ℝ} {Y : ℝ → Ω → Coord n}
    {u x : Coord n} {B : Cov n} {E : Set Ω} {k : Index n}

abbrev damping (B : Cov n) (u : Coord n) (Y : ℝ → Ω → Coord n) :=
  discount (cost B u Y)

def exponent (B : Cov n) (u : Coord n) := rate u + quadratic B u

def likelihood (B : Cov n) (u x : Coord n) (Y : ℝ → Ω → Coord n) (t : ℝ) (ω : Ω) : ℝ :=
  (damping B u Y t ω).re * radialWeight u (Y t ω) * exp (exponent B u*t) / radialWeight u x

def density (B : Cov n) (u x : Coord n) (Y : ℝ → Ω → Coord n) (t : ℝ) (ω : Ω) :=
  ENNReal.ofReal (likelihood B u x Y t ω)

def tilted (P : Measure Ω) (B : Cov n) (u x : Coord n) (Y : ℝ → Ω → Coord n) (t : ℝ) :=
  P.withDensity (density B u x Y t)

structure Model (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (Y : ℝ → Ω → Coord n)
    (B : Cov n) (u x : Coord n) : Prop extends Tests P ℱ Y (damping B u Y) u (exponent B u) where
  start : ∀ᵐ ω ∂P, Y 0 ω = x
  initial : Dirichlet.inside x
  simplex : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → Simplex (Y t ω)

theorem weight_pos (u : Coord n) (hx : ∀ i, 0 < x i) : 0 < radialWeight u x :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx i) _

omit m in
theorem likelihood_eq {ω : Ω} (ht : 0 ≤ t)
    (hc : ContinuousOn (fun s => cost B u Y s ω) (Ici 0)) :
    likelihood B u x Y t ω =
      exp (exponent B u*t - ∫ s in (0:ℝ)..t, potential B u (Y s ω)) *
        radialWeight u (Y t ω) / radialWeight u x := by
  rw [likelihood,damping,discount_eq hc ht,Complex.ofReal_re,sub_eq_add_neg,Real.exp_add]
  unfold cost
  ring

namespace Model

variable (p : Model P ℱ Y B u x)
include p

theorem positive : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → 0 < likelihood B u x Y t ω := by
  filter_upwards [p.paths] with ω hw t ht
  exact div_pos (mul_pos (mul_pos (exp_pos _) (weight_pos u (fun i =>
    ((hw.2.2 t ht).2 i).1))) (exp_pos _)) (weight_pos u p.initial.1)

theorem obs_likelihood : Observed ℱ (likelihood B u x Y) := by
  intro t ht
  have hd := p.obs t ht
  have hy := p.radial t ht
  let _ := ℱ t.toNNReal
  unfold likelihood radialWeight
  fun_prop

theorem formula : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → likelihood B u x Y t ω =
    exp (exponent B u*t - ∫ s in (0:ℝ)..t, potential B u (Y s ω)) *
      radialWeight u (Y t ω) / radialWeight u x := by
  filter_upwards [p.paths] with ω hw t ht
  refine likelihood_eq ht ?_
  intro s hs
  exact (potential_cont B u (fun j => ((hw.2.2 s hs).2 j).1)).comp_continuousWithinAt
    (f := fun s => Y s ω) (hw.1 s hs)

theorem at_zero : likelihood B u x Y 0 =ᵐ[P] fun _ => 1 := by
  filter_upwards [p.formula,p.start] with ω hw he
  simp [hw 0 le_rfl,he,(weight_pos u p.initial.1).ne']

theorem basis_eq (k : Index n) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, ↑(likelihood B u x Y t ω) * (power k (Y t ω):ℂ) =
      basis u Y (damping B u Y) k t ω * ↑(exp (exponent B u*t)) * (radialWeight u x : ℂ)⁻¹ := by
  filter_upwards [p.paths] with ω hw
  have hp := fun i => ((hw.2.2 t ht).2 i).1
  rw [likelihood,basis,mixed_eq u k _ hp,mode_eq _ _ _ hp]
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,Complex.ofReal_zero,Complex.exp_zero,
    mul_one,radialWeight,damping,discount,Complex.ofReal_re]
  push_cast
  ring

variable [IsProbabilityMeasure P]

theorem integrable_likelihood (ht : 0 ≤ t) : Integrable (likelihood B u x Y t) P := by
  have H := ((p.toPaths.integrable u 0 ht).mul_const (↑(exp (exponent B u*t)) : ℂ)).mul_const
    (radialWeight u x : ℂ)⁻¹
  refine H.re.congr ?_
  filter_upwards [p.basis_eq 0 ht] with ω hw
  simp only [← hw,power,Pi.zero_apply,pow_zero,Finset.prod_const_one,Complex.ofReal_one,mul_one]
  rfl

end Model

end FlagAreas.Change
