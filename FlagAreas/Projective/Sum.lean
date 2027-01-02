module

public import FlagAreas.Projective.Special
public import FlagAreas.Immersion.Gaussian

/-! The sum of stochastic areas determines the change in phase of the section determinant. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Projective

variable {n : ℕ} {r : Fin n} {U : Frame n} {A B D V W : Mat n}
open FlagAreas.Bundle (differential base)


open MeasureTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Frame n} {t : ℝ}
open Area SkewProduct

theorem det_lift (Z : Mat n) (a : State n) :
    (liftMatrix Z a).det =
      (normalized Z).det * Complex.exp (↑(∑ j, a j) * Complex.I) := by
  have H : liftMatrix Z a =
      normalized Z * Matrix.diagonal (fun j => Complex.exp (↑(a j) * Complex.I)) := by
    ext i j
    rw [mul_diagonal]
    rfl
  rw [H,det_mul,det_diagonal,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

variable {Y : ℝ → Ω → FullFlag n} {C : ℝ → Ω → State n}

theorem area_sum (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ Y)
    (hi : ∀ᵐ ω ∂P, Y 0 ω ∈ Normal.interior r)
    (h : IsArea P r (flagCoordinates Y r) C)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t => C t ω) (Ici 0)) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t →
      (normalized ((Y t ω).chart r)).det * Complex.exp (↑(∑ j, C t ω j) * Complex.I) =
      (normalized ((Y 0 ω).chart r)).det := by
  obtain ⟨a,q⟩ := Immersion.reconstruct hn p hi
  have he := q.identify p (p.random_affine hi) h hc
  filter_upwards [q.projection,he,q.wind_eq p,det_constant q.cont q.problem] with ω hw ha hb hd t ht
  have H := hd t ht
  rw [(hw t ht).2.2,(hw 0 le_rfl).2.2,Immersion.area_zero,det_lift,det_lift] at H
  rw [ha t ht,hb t ht]
  simpa using H

def phaseRatio (r : Fin n) (Y : ℝ → Ω → FullFlag n) (ω : Ω) (t : ℝ) :=
  (normalized ((Y 0 ω).chart r)).det / (normalized ((Y t ω).chart r)).det

theorem area_increment (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ Y)
    (hi : ∀ᵐ ω ∂P, Y 0 ω ∈ Normal.interior r)
    (h : IsArea P r (flagCoordinates Y r) C)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t => C t ω) (Ici 0)) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → increment (phaseRatio r Y ω) t = ∑ j, C t ω j := by
  obtain ⟨a,q⟩ := Immersion.reconstruct hn p hi
  have he := q.identify p (p.random_affine hi) h hc
  filter_upwards [area_sum hn p hi h hc,hc,he,q.projection] with ω hs hw ha hp
  let b (s : ℝ) := ∑ j, C s ω j
  have hb : ContinuousOn b (Ici 0) := by
    have he (j : Fin n) : ContinuousOn (fun s => C s ω j) (Ici 0) :=
      (PiLp.continuous_apply 2 _ j).comp_continuousOn hw
    unfold b; fun_prop
  have h0 : b 0 = 0 := by simp [b,ha 0 le_rfl,wind_zero]
  have H (s : ℝ) (ht : 0 ≤ s) : phaseRatio r Y ω s = Complex.exp (↑(b s) * Complex.I) := by
    have H := (hp s ht).2.2
    have hn' := det_ne_zero_of_left_inverse
      (Matrix.mem_unitaryGroup_iff'.mp (Immersion.recovered a r Y s ω).property)
    change (↑(Immersion.recovered a r Y s ω) : Mat n).det ≠ 0 at hn'
    rw [H,det_lift] at hn'
    apply (div_eq_iff (left_ne_zero_of_mul hn')).mpr
    rw [mul_comm]
    exact (hs s ht).symm
  have hz : ContinuousOn (phaseRatio r Y ω) (Ici 0) :=
    (hb.ofReal.mul (continuousOn_const (c := Complex.I))).cexp.congr fun s ht => H s ht
  intro t ht
  refine Immersion.angle_unique hz (fun s hs => by rw [H s hs];exact Complex.exp_ne_zero _)
    hb h0 ?_ ht
  intro s hs
  rw [H s hs]
  simp [Complex.norm_exp]
end FlagAreas.Projective
