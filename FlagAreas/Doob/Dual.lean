module

public import FlagAreas.Doob.Advance

/-! A common density for complementary forward and reversed observations. -/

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

variable {f : Row n → ℝ≥0∞} {g : Pinned.Path n → ℝ≥0∞} {u v : ℝ}

structure Dual (R : Measure (Pinned.Path n)) (s u : ℝ) (A B : Set (Pinned.Path n))
    (g : Pinned.Path n → ℝ≥0∞) (f : Row n → ℝ≥0∞) : Prop where
  past : Past s A
  event : MeasurableSet B
  meas : Measurable f
  forward : ∀ h : Row n → ℝ≥0∞, Measurable h →
    (∫⁻ γ in A, h (position s γ) ∂R) = ∫⁻ w, f w * h w ∂normalized n
  reverse : ∀ D, Past u D →
    (∫⁻ γ in D ∩ B, g γ ∂R) = ∫⁻ γ in D, f (position u γ) ∂R

theorem start (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hz : z ∈ regularSphere n) (p : Source b z R) (ha : Past t A) :
    Dual R t t A univ (fun γ => part b t z R A (position t γ)) (part b t z R A) := by
  refine ⟨ha,MeasurableSet.univ,part_meas (by omega) _ _ _ _ ha.meas,
    fun _ hf => restricted hn hb ht hz p ha.meas hf,?_⟩
  intro D _
  rw [inter_univ]

theorem Dual.move (h : Dual R s u A B g f)
    (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hst : s ≤ t) (he : t-s = u-v) :
    ∃ F, Dual R t v A B g F := by
  rcases hst.eq_or_lt with rfl|hst
  · have hh : u = v := by linarith
    subst v
    exact ⟨_,h⟩
  have hvu : v < u := by linarith
  refine ⟨advance b (t-s) f,h.past.mono hs hst.le,h.event,
    advance_meas (by omega) _ _ h.meas,?_,?_⟩
  · intro k hk
    rw [advance_event hn hb p hs hst h.past hk,
      h.forward _ (advance_meas (by omega) _ _ hk),adjoint hn hb (sub_pos.mpr hst) h.meas hk]
  intro D hd
  rw [h.reverse D (hd.mono hv hvu.le),advance_event hn hb p hv hvu hd h.meas,he]

omit [IsProbabilityMeasure R] in
theorem Dual.observe (h : Dual R s u A B g f) (hs : 0 ≤ s) (hu : 0 ≤ u)
    {E : Set (Row n)} (hE : MeasurableSet E) :
    Dual R s u (position s ⁻¹' E ∩ A) (position u ⁻¹' E ∩ B) g (E.indicator f) := by
  refine ⟨(seen hs hE).inter h.past,((pos_meas u) hE).inter h.event,h.meas.indicator hE,?_,?_⟩
  · intro k hk
    have H := h.forward _ (hk.indicator hE)
    rw [← Measure.restrict_restrict ((pos_meas s) hE),← lintegral_indicator ((pos_meas s) hE)]
    refine Eq.trans ?_ (H.trans ?_)
    · apply lintegral_congr
      intro γ
      by_cases hw : position s γ ∈ E <;> simp [hw]
    apply lintegral_congr
    intro w
    by_cases hw : w ∈ E <;> simp [hw]
  intro D hd
  have H := h.reverse _ ((seen hu hE).inter hd)
  rw [← inter_assoc,inter_comm D,H,← Measure.restrict_restrict ((pos_meas u) hE),
    ← lintegral_indicator ((pos_meas u) hE)]
  apply lintegral_congr
  intro γ
  by_cases hw : position u γ ∈ E <;> simp [hw]


theorem Dual.finish (h : Dual R s u A B g f)
    (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (hu : 0 < u) :
    (∫⁻ γ in B, g γ ∂R) = ∫⁻ γ in A, density b u (position s γ) z ∂R := by
  have hn' : 0 < n := by omega
  have h0 : Past u (univ : Set (Pinned.Path n)) := ⟨_,MeasurableSet.univ,preimage_univ⟩
  have H := h.reverse _ h0
  rw [univ_inter,Measure.restrict_univ,← lintegral_map h.meas (pos_meas u),
    law hn hb hu.le hz p,transition,ite_eq_left ⟨hu,hz⟩,
    lintegral_withDensity_eq_lintegral_mul _ (left_meas hn' b u z) h.meas] at H
  rw [H,h.forward _ (right_meas hn' _ _ _)]
  apply lintegral_congr_ae
  filter_upwards [regular_volume hn'] with w hw
  simp only [Pi.mul_apply,symmetric hn hb hu hz hw,mul_comm]

end FlagAreas.Doob
