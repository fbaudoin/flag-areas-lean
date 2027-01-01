module

public import FlagAreas.Lamperti.Moments

/-! Integrated mixed moment equations on rectangular past events. -/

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

variable (p : Round P ℱ X G z) (h : Driver Q B)

include p in
theorem angular_mean (L : Form n) (i j : ℕ) (U : Set Ω) (ht : 0 ≤ t) :
    ∫ x in U, test L i j (G x t).1 ∂P = moment P X U L i j t := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae p.paths] with x hx
  rw [hx.2 t ht]

include p h in
theorem rectangular (r : ℝ) (L : Form n) (i j : ℕ) (hs : 0 ≤ s) (ht : s ≤ t)
    (hu : MeasurableSet[ℱ s.toNNReal] U) (hv : MeasurableSet[past B s.toNNReal] V) :
    (∫ u in s..t, ∫ w in U ×ˢ V, drift B r G L i j u w ∂P.prod Q) =
      (∫ w in U ×ˢ V, value B r G L i j t w ∂P.prod Q) -
      ∫ w in U ×ˢ V, value B r G L i j s w ∂P.prod Q := by
  let d := i+j
  let D := factor B Q r (Euclidean.speed n) d V
  let M := moment P X U L
  have H := p.diffusion.evolution hs hu L
  have he (u) (hu' : 0 ≤ u) : (∫ w in U ×ˢ V, value B r G L i j u w ∂P.prod Q) =
      M i j u * D u := by
    simp_rw [value_eq]
    rw [setIntegral_prod_mul (fun x => test L i j (G x u).1),angular_mean p _ _ _ _ hu']
    rfl
  have he' (u) (hu' : 0 ≤ u) : (∫ w in U ×ˢ V, drift B r G L i j u w ∂P.prod Q) =
      source L i j * (M (i-1) (j-1) u * D u) := by
    simp_rw [drift_eq,integral_const_mul]
    rw [setIntegral_prod_mul (fun x => test L (i-1) (j-1) (G x u).1),angular_mean p _ _ _ _ hu']
    rfl
  have hd : ContinuousOn D (Ici s) := factor_cont h _ _ _ hs hv
  rw [he t (hs.trans ht),he s hs]
  let g (u : ℝ) := source L i j * (M (i-1) (j-1) u * D u)
  have hc : ContinuousOn g (Ici s) := continuousOn_const.mul ((H.cont _ _).mul hd)
  have hi : IntervalIntegrable g volume s t :=
    (hc.mono (by rw [uIcc_of_le ht];exact Icc_subset_Ici_self)).intervalIntegrable
  refine Eq.trans (b := ∫ u in s..t, g u) ?_
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun u => M i j u * D u)
      ht (((H.cont _ _).mul hd).mono Icc_subset_Ici_self) ?_ hi)
  · apply intervalIntegral.integral_congr
    intro u hu'
    rw [uIcc_of_le ht] at hu'
    exact he' u (hs.trans hu'.1)
  intro u hu'
  have hg : HasDerivAt D (↑(rate (Euclidean.speed n) d) * D u) u :=
    factor_deriv h _ _ _ hs hv hu'.1
  convert (H.deriv i j u hu'.1).mul hg using 1
  rw [balance]
  unfold g M d
  ring

end FlagAreas.Lamperti
