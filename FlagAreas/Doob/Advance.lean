module

public import FlagAreas.Doob.Pair

/-! Advancing a restricted density along the forward path and the reversed second half. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Doob

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}

variable [IsProbabilityMeasure R] {A B : Set (Pinned.Path n)}

def Past (s : ℝ) (A : Set (Pinned.Path n)) :=
  ∃ E : Set (ℝ≥0 → Row n), MeasurableSet E ∧ history s ⁻¹' E = A

theorem Past.meas (h : Past s A) : MeasurableSet A := by
  obtain ⟨E,hE,rfl⟩ := h
  exact history_meas s hE

theorem Past.mono (h : Past s A) (hs : 0 ≤ s) (hst : s ≤ t) : Past t A := by
  obtain ⟨E,hE,rfl⟩ := h
  let c := fun (f : ℝ≥0 → Row n) (u : ℝ≥0) => f (min s.toNNReal u)
  have hc : Measurable c := Measurable.of_eval fun _ => measurable_pi_apply _
  · refine ⟨_,hc hE,?_⟩
    rw [← preimage_comp]
    have he : c ∘ history t = history (n := n) s := by
      funext γ u
      simp only [Function.comp_apply,c,history,NNReal.coe_min,Real.coe_toNNReal _ hs,
        ← min_assoc,min_eq_right hst]
    rw [he]

theorem Past.inter (h : Past s A) (g : Past s B) : Past s (A ∩ B) := by
  obtain ⟨E,hE,rfl⟩ := h
  obtain ⟨D,hD,rfl⟩ := g
  exact ⟨_,hE.inter hD,rfl⟩

theorem seen (hs : 0 ≤ s) {E : Set (Row n)} (hE : MeasurableSet E) :
    Past s (position s ⁻¹' E) := by
  refine ⟨_,(measurable_pi_apply s.toNNReal) hE,?_⟩
  ext γ
  simp [history,Real.coe_toNNReal _ hs]

def advance (b t : ℝ) (f : Row n → ℝ≥0∞) (y : Row n) :=
  ∫⁻ w, density b t y w * f w ∂normalized n

theorem advance_meas (hn : 0 < n) (b t : ℝ) {f : Row n → ℝ≥0∞} (hf : Measurable f) :
    Measurable (advance b t f) := by
  have := normalized_prob hn
  exact ((density_meas hn b t).mul (hf.comp measurable_snd)).lintegral_prod_right'


variable {f g : Row n → ℝ≥0∞}

theorem advance_event (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hs : 0 ≤ s) (hst : s < t) (ha : Past s A) (hf : Measurable f) :
    (∫⁻ γ in A, f (position t γ) ∂R) =
      ∫⁻ γ in A, advance b (t-s) f (position s γ) ∂R := by
  obtain ⟨E,hE,rfl⟩ := ha
  have hn' : 0 < n := by omega
  have H := path_markov hn hb p hs (sub_nonneg.mpr hst.le) hE
  rw [add_sub_cancel] at H
  rw [← lintegral_map hf (pos_meas t),H,
    ← lintegral_map (advance_meas hn' b _ hf) (pos_meas s)]
  erw [Measure.lintegral_bind (stepKernel hn b (t-s)).aemeasurable hf.aemeasurable]
  apply lintegral_congr_ae
  have h : ∀ᵐ w ∂(R.restrict (history s ⁻¹' E)).map (position s), w ∈ regularSphere n :=
    (ae_map_iff (pos_meas s).aemeasurable regular_meas).mpr
      (ae_restrict_of_ae (regular_ae p s))
  filter_upwards [h] with w hw
  change (∫⁻ x, f x ∂transition b (t-s) w) = _
  rw [transition,ite_eq_left ⟨sub_pos.mpr hst,hw⟩,
    lintegral_withDensity_eq_lintegral_mul _ (left_meas hn' b _ w) hf]
  rfl

theorem adjoint (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ w, f w * advance b t g w ∂normalized n) =
      ∫⁻ y, advance b t f y * g y ∂normalized n := by
  have hn' : 0 < n := by omega
  have := normalized_prob hn'
  let F (p : Row n × Row n) := f p.1 * (density b t p.1 p.2 * g p.2)
  have hm : Measurable F := (hf.comp measurable_fst).mul
    ((density_meas hn' b t).mul (hg.comp measurable_snd))
  calc
    _ = ∫⁻ w, ∫⁻ y, F (w,y) ∂normalized n ∂normalized n := by
      apply lintegral_congr
      intro w
      exact lintegral_const_mul _ ((left_meas hn' b _ w).mul hg) |>.symm
    _ = ∫⁻ y, ∫⁻ w, F (w,y) ∂normalized n ∂normalized n :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [regular_volume hn'] with y hy
      unfold advance
      erw [← lintegral_mul_const _ ((left_meas hn' b t y).mul hf)]
      apply lintegral_congr_ae
      filter_upwards [regular_volume hn'] with w hw
      simp only [F,Pi.mul_apply,symmetric hn hb ht hy hw]
      ac_rfl

end FlagAreas.Doob
