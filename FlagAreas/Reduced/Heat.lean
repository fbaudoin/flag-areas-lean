module

public import FlagAreas.Reduced.Restriction
public import FlagAreas.Reduced.Density
public import FlagAreas.SimplexJacobi.Continuity

/-! Jacobi heat kernel and symmetry in the paper's independent coordinates. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral FlagAreas.SimplexJacobi

@[expose] public noncomputable section

namespace FlagAreas.Reduced

open FlagAreas.Koornwinder (rest)
variable {n : ℕ} {u : Shape (n+1)} {x : Coord n}


variable {y : Coord n} {s t : ℝ}

def closed (x : Coord n) := (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1

theorem closed_iff : closed x ↔ Simplex (lift x) := by
  constructor
  · intro h
    have H (i : Fin (n+1)) : 0 ≤ lift x i := by
      cases i using Fin.lastCases with
      | cast j => simpa using h.1 j
      | last => rw [lift_last];exact sub_nonneg.mpr h.2
    exact ⟨fun i => ⟨H i,(Finset.single_le_sum (f := lift x) (fun j _ => H j)
      (Finset.mem_univ i)).trans_eq (lift_sum x)⟩,lift_sum x⟩
  · intro h
    exact ⟨fun i => by simpa using (h.1 i.castSucc).1,
      sub_nonneg.mp (by simpa using (h.1 (Fin.last n)).1)⟩

theorem transfer (u : Shape (n+1)) {f : Coord (n+1) → ℝ} (hf : Measurable f) :
    ∫ x, f (lift x) ∂law u = avg u f := by
  rw [← integral_map lift_cont.measurable.aemeasurable hf.aestronglyMeasurable,lift_law,avg]

theorem symmetric (u : Shape (n+1)) {d e : ℕ} {f g : Coord n → ℝ} (hf : Poly d f) (hg : Poly e g) :
    ∫ x, generator u f x * g x ∂law u = ∫ x, f x * generator u g x ∂law u := by
  have H := SimplexJacobi.symmetric u (poly_drop hf) (poly_drop hg)
  unfold SimplexJacobi.pair at H
  rw [← transfer u ((preserves u (poly_drop hf)).mul (poly_drop hg)).continuous.measurable,
    ← transfer u ((poly_drop hf).mul (preserves u (poly_drop hg))).continuous.measurable] at H
  simpa only [project,Function.comp_apply,drop_lift] using H

def polynomial (u : Shape (n+1)) (τ : Index n) := normalized u τ ∘ lift

theorem orthonormal (u : Shape (n+1)) (τ σ : Index n) :
    ∫ x, polynomial u τ x * polynomial u σ x ∂law u = if τ = σ then 1 else 0 := by
  exact (transfer u ((normalized_poly u τ).mul (normalized_poly u σ)).continuous.measurable).trans
    (SimplexJacobi.orthonormal u τ σ)

def heat (u : Shape (n+1)) (x y : Coord n) (t : ℝ) :=
  SimplexJacobi.transition u (lift x) (lift y) t

theorem expansion (u : Shape (n+1)) (hx : closed x) (hy : closed y) (ht : 0 < t) :
    HasSum (fun τ => Real.exp (-SimplexJacobi.loss u (degree τ) * t) *
      polynomial u τ x * polynomial u τ y) (heat u x y t) :=
  SimplexJacobi.transition_series u (closed_iff.mp hx) (closed_iff.mp hy) ht

theorem heat_pos (u : Shape (n+1)) (hx : closed x) (hy : closed y) (ht : 0 < t) :
    0 < heat u x y t :=
  SimplexJacobi.transition_pos u (closed_iff.mp hx) (closed_iff.mp hy) ht

theorem measurable_right (u : Shape (n+1)) (z : Coord (n+1)) (t : ℝ) :
    Measurable (fun w => SimplexJacobi.transition u z w t) :=
  Measurable.tsum (fun i => (SimplexJacobi.term_cont u z i t).measurable)

theorem mass_one (u : Shape (n+1)) (hx : closed x) (ht : 0 < t) :
    ∫ y, heat u x y t ∂law u = 1 :=
  (transfer u (measurable_right u (lift x) t)).trans (SimplexJacobi.mass_one u (closed_iff.mp hx) ht)

theorem semigroup (u : Shape (n+1)) (hx : closed x) (hy : closed y)
    (ht : 0 < t) (hs : 0 < s) :
    ∫ z, heat u x z t * heat u z y s ∂law u = heat u x y (t+s) := by
  have hm : Measurable (fun z => SimplexJacobi.transition u z (lift y) s) := by
    simp_rw [SimplexJacobi.transition_symm u _ (lift y) s]
    exact measurable_right _ _ _
  exact (transfer u ((measurable_right u (lift x) t).mul hm)).trans
    (SimplexJacobi.semigroup u (closed_iff.mp hx) (closed_iff.mp hy) ht hs)

end FlagAreas.Reduced
