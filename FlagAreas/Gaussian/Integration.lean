module

public import FlagAreas.Gaussian.Regular

/-! Local compensation after multiplication by a path-dependent weight. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t T C : ℝ} {F G M D R : ℝ → Ω → ℂ}
    {A : Set Ω}

def drift (D R F G : ℝ → Ω → ℂ) (u : ℝ) (x : Ω) :=
  R u x * F u x + D u x * G u x

omit m in
theorem accumulated_deriv {x : Ω} (h : ContinuousOn (fun u => G u x) (Ici 0))
    (ht : 0 ≤ t) : HasDerivAt (fun u => accumulated G u x) (G t x) t := by
  have hc : Continuous (fun r : ℝ => G (max r 0) x) :=
    h.comp_continuous (by fun_prop) (fun _ => le_max_right _ _)
  have H := intervalIntegral.integral_hasDerivAt_right (a := 0)
    (hc.intervalIntegrable _ t) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simpa only [max_eq_left ht] using! H

theorem product_comp (w : Weight P ℱ D R) (h : Regular P ℱ M)
    (he : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → M t x = compensated F G t x)
    (hf : ∀ᵐ x ∂P, ContinuousOn (fun u => F u x) (Ici 0))
    (hg : ∀ᵐ x ∂P, ContinuousOn (fun u => G u x) (Ici 0)) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → product M D R t x =
      compensated (fun u y => D u y * F u y) (drift D R F G) t x := by
  filter_upwards [w.paths,h.paths,he,hf,hg,product_eq w h] with x hw hm hx f g hp t ht
  have hc : ContinuousOn (fun u => accumulated G u x) (Ici 0) :=
    fun u hu => (accumulated_deriv g hu).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (fun u => R u x * accumulated G u x + D u x * G u x) (Ici 0) :=
    (hw.2.1.mul hc).add (hw.1.mul g)
  have hd : ContinuousOn (fun u => drift D R F G u x) (Ici 0) :=
    (hw.2.1.mul f).add (hw.1.mul g)
  have hi : ContinuousOn (fun u => R u x * M u x) (Ici 0) := hw.2.1.mul hm
  have H : (∫ u in (0:ℝ)..t, (R u x * accumulated G u x + D u x * G u x)) =
      D t x * accumulated G t x - D 0 x * accumulated G 0 x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      ((hw.1.mul hc).mono Icc_subset_Ici_self) (fun u hu =>
        (hw.2.2.1 u hu.1).mul (accumulated_deriv g hu.1.le))
      (hc'.mono (cut le_rfl ht)).intervalIntegrable
  have E : (∫ u in (0:ℝ)..t, drift D R F G u x) =
      (∫ u in (0:ℝ)..t, R u x * M u x) + (D t x * accumulated G t x - D 0 x * accumulated G 0 x) := by
    rw [← H,← intervalIntegral.integral_add (hi.mono (cut le_rfl ht)).intervalIntegrable
      (hc'.mono (cut le_rfl ht)).intervalIntegrable]
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only [drift]
    rw [hx u (cut le_rfl ht hu),compensated]
    ring
  rw [hp t ht,compensated,integral_eq hd ht,E,hx t ht,compensated,
    show accumulated G 0 x = 0 by simp [accumulated]]
  ring


variable {E : Type*} [MetricSpace E] {X : ℝ → Ω → E} [IsProbabilityMeasure P]

theorem Weight.chart (w : Weight P ℱ D R) {z : E} (p : ChartTest P ℱ X F G z) :
    LocalChart P ℱ X (fun u y => D u y * F u y) (drift D R F G) z := by
  obtain ⟨δ,f,g,hd,q,b,hf,he⟩ := p
  obtain ⟨N,hN,hM⟩ := regular_of_local q b hf
  have H := hN.weighted w
  have eq := product_comp w hN hM hf b.paths
  refine ⟨δ,_,_,hd,H.local_test eq,?_,?_,?_,?_⟩
  · intro T ht
    obtain ⟨C,hC,hb⟩ := H.bounded _ ht
    refine ⟨C,hC,?_⟩
    filter_upwards [hb,eq] with x hx h t ht'
    rw [← h t ht'.1]
    exact hx _ ht'
  · filter_upwards [w.paths,hf,b.paths] with x hw h h'
    exact (hw.2.1.mul h).add (hw.1.mul h')
  · filter_upwards [w.paths,hf] with x hw h
    exact hw.1.mul h
  · filter_upwards [he] with x hx t ht hdist
    obtain ⟨h₁,h₂⟩ := hx t ht hdist
    simp [drift,h₁,h₂]

end FlagAreas.Gaussian
