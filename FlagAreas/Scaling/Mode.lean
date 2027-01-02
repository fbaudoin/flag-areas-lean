module

public import FlagAreas.Gaussian.Whole
public import FlagAreas.Berger.Evolution

/-! Propagation of a Fourier mode multiplied by any bounded past observation. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Gaussian
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Scaling

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {B : Cov n} {S T : ℝ≥0} {f : Ω → ℂ} {u : Coord n} {b : ℝ}
    [IsProbabilityMeasure P]

structure Model (P : Measure Ω) (ℱ : Filtration ℝ≥0 m)
    (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) (B : Cov n) : Prop where
  interior : InteriorPaths P Y A
  adapted : ∀ t : ℝ≥0, Measurable[ℱ t] (A t)
  avoid : AvoidsBoundary P Y
  modes : ∀ v, Tests P ℱ Y (Gaussian.phase v A) v (rate v + quadratic B v)

theorem propagate {Z : ℝ → Ω → ℂ} (q : Tests P ℱ Y Z u b)
    (hf : Measurable[ℱ S] f) (hb : ∀ᵐ ω ∂P, ‖f ω‖ ≤ 1) (ht : (S : ℝ) ≤ t) :
    (∫ ω, f ω * basis u Y Z 0 t ω ∂P) =
      (∫ ω, f ω * basis u Y Z 0 S ω ∂P) * ↑(Real.exp (-b * (t-S))) := by
  let W := scale f Z
  let M := momentOn P Y W u univ 0
  have H := q.after hf hb
  have hc : ContinuousOn M (Ici (S : ℝ)) := H.moment_cont u univ 0 S.coe_nonneg
  have hd (r : ℝ) (hr : S < r) : HasDerivAt M (-M r * ↑b) r := by
    simpa [rhs,Endpoint.gain,degree,loss,M,W] using
      H.deriv (s := S) le_rfl MeasurableSet.univ hr 0
  have e : M t * ↑(Real.exp (b*t)) = M S * ↑(Real.exp (b*S)) := by
    apply Berger.zero_deriv (hc.mul (show ContinuousOn
      (fun r => (↑(Real.exp (b*r)) : ℂ)) (Ici (S : ℝ)) by fun_prop)) _ ht
    intro r hr
    convert! (hd r hr).mul (((hasDerivAt_id' r).const_mul b).exp.ofReal_comp) using 1
    push_cast
    ring
  have eq : M t = M S * ↑(Real.exp (-b*(t-S))) := by
    rw [show -b * (t-S) = b*S + -(b*t) by ring,Real.exp_add,Real.exp_neg,
      Complex.ofReal_mul,Complex.ofReal_inv,← mul_assoc,← e,mul_inv_cancel_right₀]
    exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  simpa only [M,momentOn,W,Measure.restrict_univ,basis,scale,mul_assoc] using eq


def wave (u : State n) (t : ℝ) (a : State n) :=
  Complex.exp (↑(inner ℝ (t⁻¹ • a) u) * Complex.I)

theorem wave_unit (u : State n) (t : ℝ) (a : State n) :
    ‖wave u t a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_sub (u : State n) (t : ℝ) (a z : State n) :
    wave u t (a-z) = wave u t a * wave u t (-z) := by
  simp only [wave,sub_eq_add_neg,smul_add,inner_add_left,Complex.ofReal_add,
    add_mul,Complex.exp_add]

def decay (B : Cov n) (u : State n) (t r : ℝ) :=
  let v : Coord n := fun i => u i / t
  Real.exp (-(rate v + quadratic B v) * r)

omit [IsProbabilityMeasure P] in
theorem Model.basis_wave (h : Model P ℱ Y A B) (u : State n) (ht : 0 < t)
    (hs : 0 ≤ s) :
    let v : Coord n := fun i => u i / t
    ∀ᵐ ω ∂P, basis v Y (Gaussian.phase v A) 0 s ω =
      ↑(terminalWeight u t (Y s ω)) * wave u t (A s ω) := by
  let v : Coord n := fun i => u i / t
  filter_upwards [h.interior.paths] with ω hw
  have hp := fun j => (hw.2.2 s hs j).1
  rw [phase_eq,mixed_eq v 0 _ hp]
  simp only [power,Pi.zero_apply,pow_zero,Finset.prod_const_one,Complex.ofReal_one,mul_one]
  exact mode_scaled u _ _ hp ht

theorem Model.weighted (h : Model P ℱ Y A B) (u : State n) (ht : 0 < t)
    (hf : Measurable[ℱ S] f) (hb : ∀ ω, ‖f ω‖ = 1) (hT : S ≤ T) :
    (∫ ω, ↑(terminalWeight u t (Y T ω)) * (f ω * wave u t (A T ω - A S ω)) ∂P) =
      (∫ ω, ↑(terminalWeight u t (Y S ω)) * f ω ∂P) * ↑(decay B u t (T-S)) := by
  let g (ω : Ω) := f ω * wave u t (-A S ω)
  have hc : Continuous (fun z : State n => wave u t (-z)) := by unfold wave; fun_prop
  have hg : Measurable[ℱ S] g := hf.mul (hc.measurable.comp (h.adapted S))
  have hg' : ∀ᵐ ω ∂P, ‖g ω‖ ≤ 1 := .of_forall fun ω => by
    simp [g,hb,wave_unit]
  have H := propagate (h.modes (fun i => u i / t)) hg hg' (show (S : ℝ) ≤ T from hT)
  refine Eq.trans ?_ (H.trans ?_)
  · apply integral_congr_ae
    filter_upwards [h.basis_wave u ht T.coe_nonneg] with ω hw
    rw [hw,wave_sub]
    unfold g
    ring
  congr 1
  apply integral_congr_ae
  filter_upwards [h.basis_wave u ht S.coe_nonneg] with ω hw
  have he := wave_sub u t (A S ω) (A S ω)
  simp only [sub_self,wave,smul_zero,inner_zero_left,Complex.ofReal_zero,zero_mul,Complex.exp_zero]
    at he
  rw [hw]
  unfold g
  unfold wave
  linear_combination -f ω * ↑(terminalWeight u t (Y S ω)) * he

end FlagAreas.Scaling
