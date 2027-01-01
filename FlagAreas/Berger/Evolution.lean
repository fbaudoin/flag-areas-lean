module

public import FlagAreas.Berger.Powers

/-! Propagation of complex moments on a past event. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {Z : ℝ → Ω → Row n}
    {s t b : ℝ} {A : Set Ω}

def moment (P : Measure Ω) (Z : ℝ → Ω → Row n) (A : Set Ω)
    (L : Form n) (p q : ℕ) (t : ℝ) :=
  ∫ ω in A, test L p q (Z t ω) ∂P

theorem Diffusion.test_int (h : Diffusion b P ℱ Z) (L : Form n) (p q : ℕ) (ht : 0 ≤ t) :
    Integrable (fun ω => test L p q (Z t ω)) P := by
  have H := h.bounded (test_smooth L p q)
  obtain ⟨C,_,hb⟩ := H.bounded
  exact (integrable_const C).mono' (H.obs t ht) (hb.mono fun _ hw => (hw t ht).1)

theorem Diffusion.moment_cont (h : Diffusion b P ℱ Z) (A : Set Ω) (L : Form n) (p q : ℕ)
    (hs : 0 ≤ s) : ContinuousOn (moment P Z A L p q) (Ici s) := by
  have H := h.bounded (test_smooth L p q)
  obtain ⟨C,_,hb⟩ := H.bounded
  exact continuousOn_of_dominated (μ := P.restrict A) (bound := fun _ => C)
    (F := fun t ω => test L p q (Z t ω))
    (fun t ht => (H.obs t (hs.trans ht)).restrict)
    (fun t ht => ae_restrict_of_ae (hb.mono fun _ hw => (hw t (hs.trans ht)).1))
    (integrable_const _) (ae_restrict_of_ae (h.paths.mono fun _ hw =>
      ((test_smooth L p q).continuous.comp_continuousOn hw.1).mono (Ici_subset_Ici.mpr hs)))

structure Evolution (L : Form n) (b s : ℝ) (M : ℕ → ℕ → ℝ → ℂ) : Prop where
  cont : ∀ p q, ContinuousOn (M p q) (Ici s)
  deriv : ∀ p q t, s < t → HasDerivAt (M p q)
    (source L p q * M (p-1) (q-1) t - ↑(decay n b p q) * M p q t) t

theorem Diffusion.evolution (h : Diffusion b P ℱ Z) (hs : 0 ≤ s)
    (ha : MeasurableSet[ℱ s.toNNReal] A) (L : Form n) :
    Evolution L b s (moment P Z A L) := by
  refine ⟨fun p q => h.moment_cont _ _ p q hs,?_⟩
  intro p q r hr
  have ht := hs.trans hr.le
  have H := Uniqueness.event_deriv (h.tests _ (test_smooth L p q))
    (h.bounded (test_smooth L p q)) hs ha hr
  simp_rw [generator_test] at H
  rw [integral_sub ((h.test_int L _ _ ht).restrict.const_mul _)
    ((h.test_int L _ _ ht).restrict.const_mul _),integral_const_mul,integral_const_mul] at H
  exact H

theorem zero_deriv {f : ℝ → ℂ} (h : ContinuousOn f (Ici s))
    (hd : ∀ r, s < r → HasDerivAt f 0 r) (ht : s ≤ t) : f t = f s := by
  rcases ht.eq_or_lt with he|ht
  · rw [he]
  have H : ∀ r ∈ Ioi s, f r = f t := fun r hr =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hr ht
  have hc := (h s (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
  exact (tendsto_nhds_unique hc (tendsto_const_nhds.congr'
    (eventually_mem_nhdsWithin.mono fun r hr => (H r hr).symm))).symm

theorem Evolution.unique {M N : ℕ → ℕ → ℝ → ℂ} {L : Form n}
    (h : Evolution L b s M) (g : Evolution L b s N) (hi : ∀ p q, M p q s = N p q s)
    (p q : ℕ) (ht : s ≤ t) : M p q t = N p q t := by
  induction p using Nat.strong_induction_on generalizing q t with
  | ind p ih =>
    let c := decay n b p q
    let F (r : ℝ) := (M p q r - N p q r) * ↑(Real.exp (c*r))
    have hc : ContinuousOn F (Ici s) :=
      ((h.cont p q).sub (g.cont p q)).mul (by fun_prop)
    have hd (r : ℝ) (hr : s < r) : HasDerivAt F 0 r := by
      have he : source L p q * M (p-1) (q-1) r = source L p q * N (p-1) (q-1) r := by
        by_cases hp : p = 0
        · simp [source,hp]
        · rw [ih _ (by omega : p-1 < p) _ hr.le]
      convert ((h.deriv p q r hr).sub (g.deriv p q r hr)).mul
        (((hasDerivAt_id' r).const_mul c).exp.ofReal_comp) using 1
      rw [he]
      simp only [c,Pi.sub_apply]
      push_cast
      ring
    have H := zero_deriv hc hd ht
    simpa [F,hi,Real.exp_ne_zero,sub_eq_zero] using H

end FlagAreas.Berger
