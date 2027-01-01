module

public import FlagAreas.Girsanov.Primitive

/-! Subtract the time integral of the covariance-weighted predictable shift. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Girsanov

open Driver Rotate ProbabilityTheory

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {R : ℝ → Ω → Rotate.Vector n} {u : Rotate.Vector n}

variable {x : Ω} {g : Rotate.Vector n → ℝ}

def displace (c : Rates n) (R : ℝ → Ω → Rotate.Vector n) (B : Noise n Ω) : Noise n Ω :=
  fun i j t x => B i j t x - (c (i,j):ℝ) * primitive (fun a => a (i,j)) R t x

omit [IsProbabilityMeasure P] in
theorem adapted (b : Brownian P ℱ B c) (h : Observed ℱ R) (i j : Fin n) (ht : 0 ≤ t) :
    Measurable[ℱ t.toNNReal] (displace c R B i j t) := by
  have H := primitive_meas h (continuous_apply (i,j)) ht
  have K := b.adapted i j t ht
  let _ := ℱ t.toNNReal
  exact K.sub (H.const_mul _)

omit [IsProbabilityMeasure P] in
theorem paths (b : Brownian P ℱ B c) (h : ∀ᵐ x ∂P, ContinuousOn (fun t => R t x) (Ici 0)) :
    ∀ᵐ x ∂P, ∀ i j, displace c R B i j 0 x = 0 ∧
      ContinuousOn (fun t => displace c R B i j t x) (Ici 0) := by
  filter_upwards [b.paths,h] with x hx hc i j
  refine ⟨?_,(hx i j).2.sub (continuousOn_const.mul (primitive_cont hc (continuous_apply (i,j))))⟩
  simp [displace,(hx i j).1,primitive_eq hc (continuous_apply (i,j)) le_rfl]

omit m in
theorem interval (hc : ContinuousOn (fun t => R t x) (Ici 0))
    (hg : Continuous g) (hs : 0 ≤ s) (ht : s ≤ t) :
    IntervalIntegrable (fun v => g (R v x)) volume s t :=
  ((hg.comp_continuousOn hc).mono (show Set.uIcc s t ⊆ Ici 0 by
    rw [uIcc_of_le ht]; exact fun _ h => hs.trans h.1)).intervalIntegrable

omit m in
theorem split_integral (hc : ContinuousOn (fun t => R t x) (Ici 0))
    (hg : Continuous g) (hs : 0 ≤ s) (ht : s ≤ t) :
    (∫ v in s..t, g (R v x)) = (∫ v in (0:ℝ)..t, g (R v x)) - ∫ v in (0:ℝ)..s, g (R v x) :=
  eq_sub_iff_add_eq.mpr ((add_comm _ _).trans
    (intervalIntegral.integral_add_adjacent_intervals (interval hc hg le_rfl hs) (interval hc hg hs ht)))

omit m in
theorem dot_displace (hc : ContinuousOn (fun t => R t x) (Ici 0))
    (hs : 0 ≤ s) (ht : s ≤ t) :
    dot u (Driver.delta (displace c R B) s t x) =
    dot u (Driver.delta B s t x) - ∫ v in s..t, cov c u (R v x) := by
  unfold cov dot
  rw [intervalIntegral.integral_finsetSum (f := fun i v => (c i : ℝ) * u i * R v x i)
    (fun i _ => (interval hc (continuous_apply i) hs ht).const_mul _),← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Driver.delta,displace,primitive_eq hc (continuous_apply i) (hs.trans ht),
    primitive_eq hc (continuous_apply i) hs,intervalIntegral.integral_const_mul,
    split_integral hc (continuous_apply i) hs ht]
  ring

omit m in
theorem argument_limit (hc : ContinuousOn (fun t => R t x) (Ici 0))
    (hs : 0 ≤ s) (ht : 0 ≤ T) (M : Mesh T) :
    Tendsto (fun N => argument c R B u s M N (M.size N) x) atTop
      (𝓝 (dot u (Driver.delta (displace c R B) s (T+s) x))) := by
  rw [dot_displace hc hs (by linarith)]
  apply (tendsto_const_nhds.sub (riemann_shift hc (cov_cont c u) hs ht M)).congr'
  filter_upwards [M.finish] with N hN
  simp only [argument,hN]

end FlagAreas.Girsanov
