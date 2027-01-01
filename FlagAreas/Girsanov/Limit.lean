module

public import FlagAreas.Girsanov.Exponential
public import FlagAreas.Girsanov.Displace
public import FlagAreas.Girsanov.Scheffe

/-! Limit of the discrete tilted Fourier identity for a true exponential martingale. -/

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

variable {Z W : Ω → ℝ}

omit m in
theorem absolute (a : ℝ) (ha : 0 ≤ a) (x : Ω) :
    (↑‖(a:ℂ) * multiplier c R B u s M N j x‖ : ℂ) =
      (a:ℂ) * multiplier c R B 0 s M N j x := by
  simp [multiplier,Complex.norm_real,Real.norm_of_nonneg ha,
    argument,dot,cov,accum,wave,
    Complex.norm_exp,Complex.mul_re]

theorem mean_norm (b : Brownian P ℱ B c) (h : Observed ℱ R)
    (hs : 0 ≤ s) (ht : 0 ≤ T) (hz : Measurable[ℱ s.toNNReal] Z)
    (hi : Integrable Z P) (ha : ∀ᵐ x ∂P, 0 ≤ Z x)
    (u : Rotate.Vector n) (M : Mesh T) (N j : ℕ) :
    (∫ x, ‖(Z x:ℂ) * multiplier c R B u s M N j x‖ ∂P) = ∫ x, Z x ∂P := by
  have K := mean b h hs ht (Complex.continuous_ofReal.measurable.comp hz) hi.ofReal 0 M N j
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  refine Eq.trans (integral_congr_ae (ha.mono fun x hx => absolute (Z x) hx x)) ?_
  simpa [Rotate.rate] using K.2

omit [IsProbabilityMeasure P] in
theorem delta_observed (b : Brownian P ℱ B c) (h : Observed ℱ R) (hs : 0 ≤ s) (ht : s ≤ t) :
    Measurable[ℱ t.toNNReal] (Driver.delta (displace c R B) s t) := by
  have h₁ (i j : Fin n) := (adapted b h i j hs).mono (ℱ.mono (Real.toNNReal_mono ht)) le_rfl
  have h₂ (i j : Fin n) := adapted b h i j (hs.trans ht)
  let _ := ℱ t.toNNReal
  exact Measurable.of_eval fun i => (h₂ i.1 i.2).sub (h₁ i.1 i.2)

theorem limit (b : Brownian P ℱ B c) (h : Observed ℱ R)
    (hc : ∀ᵐ x ∂P, ContinuousOn (fun t => R t x) (Ici 0))
    (hs : 0 ≤ s) (ht : 0 ≤ T) (hz : Measurable[ℱ s.toNNReal] Z)
    (hi : Integrable Z P) (ha : ∀ᵐ x ∂P, 0 ≤ Z x)
    (hw : Integrable W P) (hw' : ∀ᵐ x ∂P, 0 ≤ W x)
    (he : (∫ x, W x ∂P) = ∫ x, Z x ∂P)
    (M : Mesh T) {X : Ω → ℝ}
    (hy : TendstoInMeasure P (fun N => Rotate.running R B s M N (M.size N)) atTop X)
    (heq : ∀ᵐ x ∂P, W x = Z x * Real.exp (X x - ∫ v in s..T+s, Rotate.rate c (R v x)))
    (u : Rotate.Vector n) :
    (∫ x, (W x:ℂ) * wave (dot u (Driver.delta (displace c R B) s (T+s) x)) ∂P) =
      (∫ x, (Z x:ℂ) ∂P) * ↑(Real.exp (-Rotate.rate c u * T)) := by
  obtain ⟨k,hk,h'⟩ := hy.exists_seq_tendsto_ae
  have K (i : ℕ) := mean b h hs ht (Complex.continuous_ofReal.measurable.comp hz) hi.ofReal u M
    (k i) (M.size (k i))
  have hd := (delta_observed b h hs (show s ≤ T+s by linarith)).mono (ℱ.le _) le_rfl
  have hv : Continuous wave := by unfold wave; fun_prop
  have hd' : Continuous (dot u) := by unfold dot; fun_prop
  have H := scheffe (fun i => (K i).1)
    ((show Integrable (fun x => (W x:ℂ)) P from hw.ofReal).mul_bdd ((hv.comp hd').measurable.comp hd).aestronglyMeasurable
      (.of_forall fun _ => (wave_norm _).le))
  refine tendsto_nhds_unique (H ?_ ?_) (tendsto_const_nhds.congr' ?_)
  · intro i
    simp only [Function.comp_apply]
    rw [mean_norm b h hs ht hz hi ha,← he]
    exact integral_congr_ae (hw'.mono fun x hx => by
      simp only [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg hx])
  · filter_upwards [hc,h',heq] with x hx h1 h2
    have hu := (riemann_shift hx (rate_cont c) hs ht M).comp hk.tendsto_atTop
    have hv' := (argument_limit (c := c) (B := B) (u := u) hx hs ht M).comp hk.tendsto_atTop
    have H' := (tendsto_const_nhds (x := (Z x:ℂ))).mul
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_exp.continuousAt.tendsto.comp (h1.sub hu))).mul
          (hv.continuousAt.tendsto.comp hv'))
    simp only [h2,Complex.ofReal_mul,mul_assoc]
    exact H'
  · filter_upwards [hk.tendsto_atTop.eventually M.finish] with i hi'
    exact ((K i).2.trans (by simp only [hi',Function.comp_apply])).symm

end FlagAreas.Girsanov
