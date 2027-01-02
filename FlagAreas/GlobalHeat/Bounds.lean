module

public import FlagAreas.GlobalHeat.Law

/-! Compactness bounds and real integral identities for the global heat kernel. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.GlobalHeat

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge Spectral
open scoped FlagAreas.Normal
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}


open Spherical
open FlagAreas.Normal (haar)
open Matrix
variable {r : Fin n} {V W : Frame n}

theorem sphere_ae (hn : 0 < n) : ∀ᵐ w ∂normalized n, OnSphere w :=
  (Doob.regular_volume hn).mono fun _ hw => hw.2

theorem bounds (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) :
    ∃ c C : ℝ, 0 < c ∧ c < 1 ∧ 0 < C ∧
      ∀ z w : Row n, OnSphere z → OnSphere w → c ≤ kernel b t z w ∧ kernel b t z w ≤ C := by
  let r : Fin n := ⟨0,by omega⟩
  have H : IsCompact (sphereSet n ×ˢ sphereSet n) := sphere_compact.prod sphere_compact
  have h : (sphereSet n).Nonempty := ⟨_,(project r 1).property⟩
  obtain ⟨⟨z,w⟩,⟨hz,hw⟩,he⟩ := H.exists_isMinOn (h.prod h) (continuous hn hb ht)
  obtain ⟨C,hC⟩ := H.exists_bound_of_continuousOn (continuous hn hb ht)
  refine ⟨min (kernel b t z w) (1/2),|C|+1,lt_min (positive hn hb ht hz hw)
    (by norm_num),lt_of_le_of_lt (min_le_right _ _) (by norm_num),by positivity,?_⟩
  intro u v hu hv
  refine ⟨(min_le_left _ _).trans (he (show (u,v) ∈ sphereSet n ×ˢ sphereSet n from ⟨hu,hv⟩)),
    (le_abs_self _).trans ?_⟩
  exact (hC (u,v) ⟨hu,hv⟩).trans ((le_abs_self C).trans (by linarith))

theorem integrable (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hz : OnSphere z) :
    Integrable (kernel b t z) (normalized n) := by
  have := Doob.normalized_prob (n := n) (by omega)
  obtain ⟨c,C,_,_,_,h⟩ := bounds hn hb ht
  apply Integrable.mono' (integrable_const C) (measurable hn hb ht).of_uncurry_left.aestronglyMeasurable
  filter_upwards [sphere_ae (by omega)] with w hw
  rw [Real.norm_eq_abs,abs_of_pos (positive hn hb ht hz hw)]
  exact (h z w hz hw).2

theorem integral (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hz : OnSphere z) :
    ∫ w, kernel b t z w ∂normalized n = 1 := by
  have h := (sphere_ae (n := n) (by omega)).mono fun _ hw => (positive hn hb ht hz hw).le
  rw [integral_eq_lintegral_of_nonneg_ae h (integrable hn hb ht hz).aestronglyMeasurable,
    ← show ∫⁻ w, density b t z w ∂normalized n =
      ∫⁻ w, ENNReal.ofReal (kernel b t z w) ∂normalized n from rfl,mass hn hb ht hz,
    ENNReal.toReal_one]


theorem prod_integrable (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hs : 0 < s)
    (hz : OnSphere z) (hy : OnSphere y) :
    Integrable (fun w => kernel b t z w * kernel b s y w) (normalized n) := by
  obtain ⟨c,C,_,_,_,h⟩ := bounds hn hb ht
  apply Integrable.mono' ((integrable hn hb hs hy).norm.const_mul C)
    ((integrable hn hb ht hz).aestronglyMeasurable.mul
      (integrable hn hb hs hy).aestronglyMeasurable)
  filter_upwards [sphere_ae (by omega)] with w hw
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_pos (positive hn hb ht hz hw)]
  exact mul_le_mul_of_nonneg_right (h z w hz hw).2 (norm_nonneg _)

theorem compose (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hs : 0 < s)
    (hz : OnSphere z) (hy : OnSphere y) :
    (∫ w, kernel b t z w * kernel b s y w ∂normalized n) = kernel b (t+s) z y := by
  have H := (sphere_ae (n := n) (by omega)).mono fun _ hw =>
    (mul_pos (positive hn hb ht hz hw) (positive hn hb hs hy hw)).le
  have he : (∫⁻ w, ENNReal.ofReal (kernel b t z w * kernel b s y w) ∂normalized n) =
      density b (t+s) z y := by
    refine Eq.trans ?_ (convolution hn hb ht hs hz hy)
    apply lintegral_congr_ae
    filter_upwards [sphere_ae (by omega)] with w hw
    rw [ENNReal.ofReal_mul (positive hn hb ht hz hw).le,symmetric hn hb hs hw hy]
    rfl
  rw [integral_eq_lintegral_of_nonneg_ae H
    (prod_integrable hn hb ht hs hz hy).aestronglyMeasurable,he,density,
    ENNReal.toReal_ofReal (positive hn hb (add_pos ht hs) hz hy).le]

end FlagAreas.GlobalHeat
