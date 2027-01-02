module

public import FlagAreas.JacobiProcess.Transition

/-! Finite polynomial evolution from time zero and the backward equation. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}


open SimplexJacobi (generator normalized normalized_poly raw raw_poly component normSq)
open Koornwinder (indices)
variable {d : ℕ} {f : Coord (n+1) → ℝ}

theorem diagonal (u : Shape (n+1)) (hx : Simplex x) (ht : 0 ≤ t) (τ : Index n) :
    ∫ z, raw u τ z ∂transition u t x =
      raw u τ x * Real.exp (-SimplexJacobi.loss u (degree τ) * t) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  have H := SimplexJacobi.eigenfunction u hx ht τ
  rw [← integrate u hx ht] at H
  unfold SimplexJacobi.normalized at H
  rw [integral_div,div_mul_eq_mul_div] at H
  exact (div_left_inj₀ (Real.sqrt_pos.mpr (SimplexJacobi.normSq_pos u τ)).ne').mp H

theorem finite (u : Shape (n+1)) (hx : Simplex x) (ht : 0 ≤ t) (hf : Poly d f) :
    ∫ z, f z ∂transition u t x =
      ∑ τ ∈ indices n d, component u τ f / normSq u τ *
        (raw u τ x * Real.exp (-SimplexJacobi.loss u (degree τ) * t)) := by
  have e : f =ᵐ[transition u t x] fun z =>
      ∑ τ ∈ indices n d, component u τ f / normSq u τ * raw u τ z := by
    filter_upwards [support u hx t] with z hz
    refine (SimplexJacobi.poly_expansion u hf hz).symm.trans ?_
    exact Finset.sum_congr rfl fun τ _ => by ring
  rw [integral_congr_ae e,integral_finsetSum _ (fun τ _ =>
    (compact_int (raw_poly u τ).continuous (support u hx t)).const_mul _)]
  simp_rw [integral_const_mul,diagonal u hx ht]

theorem backward (u : Shape (n+1)) (hx : Simplex x) (ht : 0 ≤ t) (hf : Poly d f) :
    HasDerivWithinAt (fun s => ∫ z, f z ∂transition u s x)
      (∫ z, generator u f z ∂transition u t x) (Ici 0) t := by
  rw [finite u hx ht (SimplexJacobi.preserves u hf)]
  let F (τ : Index n) (s : ℝ) :=
    component u τ f / normSq u τ * (raw u τ x * Real.exp (-SimplexJacobi.loss u (degree τ) * s))
  refine HasDerivWithinAt.congr (f := fun s => ∑ τ ∈ indices n d, F τ s) ?_
    (fun s hs => finite u hx hs hf) (finite u hx ht hf)
  apply HasDerivWithinAt.fun_sum
  intro τ _
  rw [SimplexJacobi.component_generator u τ hf]
  convert (((((hasDerivAt_id' t).const_mul (-SimplexJacobi.loss u (degree τ))).exp).const_mul
    (raw u τ x)).const_mul (component u τ f / normSq u τ)).hasDerivWithinAt using 1
  ring

end FlagAreas.JacobiProcess
