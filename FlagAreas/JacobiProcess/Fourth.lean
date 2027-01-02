module

public import FlagAreas.JacobiProcess.Increment

/-! Quadratic fourth moment estimates directly from the backward equation. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}


open SimplexJacobi (generator)

theorem mean_bound (u : Shape (n+1)) (hx : Simplex x) (ht : 0 ≤ t) (i : Fin (n+1))
    (m : ℕ) (hm : 0 < m) {C : ℝ}
    (h : ∀ s ∈ Icc (0:ℝ) t, ‖∫ z, generator u (delta i (x i) m) z ∂transition u s x‖ ≤ C) :
    ∫ z, delta i (x i) m z ∂transition u t x ≤ C * t := by
  have H := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s (hs : s ∈ Icc (0:ℝ) t) => (backward u hx hs.1 (delta_poly i (x i) m)).mono Icc_subset_Ici_self) h
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  rw [transition_zero,integral_dirac,show delta i (x i) m x = 0 by simp [delta,hm.ne'],
    sub_zero,sub_zero,Real.norm_of_nonneg ht] at H
  exact (le_abs_self _).trans H

theorem second (u : Shape (n+1)) (hx : Simplex x) (ht : 0 ≤ t) (i : Fin (n+1)) :
    ∫ z, delta i (x i) 2 z ∂transition u t x ≤ cap u * t := by
  apply mean_bound u hx ht i 2 (by decide)
  intro s _
  have H : ∀ᵐ z ∂transition u s x, ‖generator u (delta i (x i) 2) z‖ ≤ cap u :=
    (support u hx s).mono fun _ hz => (delta_bound u i (hx.1 i) hz).1
  simpa using norm_integral_le_of_norm_le_const H

theorem fourth (u : Shape (n+1)) (hx : Simplex x) (ht : 0 ≤ t) (i : Fin (n+1)) :
    ∫ z, delta i (x i) 4 z ∂transition u t x ≤ cap u ^ 2 * t ^ 2 := by
  rw [show cap u ^ 2 * t ^ 2 = cap u * (cap u * t) * t by ring]
  apply mean_bound u hx ht i 4 (by decide)
  intro s hs
  have hp := (cap_pos u).le
  have hb := (second u hx hs.1 i).trans (mul_le_mul_of_nonneg_left hs.2 hp)
  apply le_trans _ (mul_le_mul_of_nonneg_left hb hp)
  rw [← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono_ae
    (compact_int (SimplexJacobi.preserves u (delta_poly i (x i) 4)).continuous (support u hx s)).norm
    ((compact_int (delta_poly i (x i) 2).continuous (support u hx s)).const_mul _) ?_
  exact (support u hx s).mono fun _ hz => (delta_bound u i (hx.1 i) hz).2

end FlagAreas.JacobiProcess
