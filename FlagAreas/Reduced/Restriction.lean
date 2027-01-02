module

public import FlagAreas.Reduced.Operator
public import FlagAreas.SimplexJacobi.Recurrence

/-! Restriction of the generator is independent of the polynomial extension. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral FlagAreas.SimplexJacobi

@[expose] public noncomputable section

namespace FlagAreas.Reduced

open FlagAreas.Koornwinder (rest)
variable {n : ℕ} {u : Shape (n+1)} {x : Coord n}


theorem pullback {m d : ℕ} {f : Coord m → ℝ} (hf : Poly d f) {L : Coord n → Coord m}
    (hL : ∀ i, Poly 1 (fun z => L z i)) : Poly d (f ∘ L) := by
  induction hf with
  | mon p hp =>
    suffices H : Poly (degree p) (power p ∘ L) from H.mono hp
    clear hp
    induction p using (measure degree).wf.induction with
    | h p ih =>
      by_cases hz : p = 0
      · subst p
        simpa [power,Function.comp_def] using (Poly.const (n := n) (d := degree (0 : Index m)) 1)
      obtain ⟨i,hi⟩ : ∃ i, p i ≠ 0 := by
        by_contra! h
        exact hz (funext h)
      have H := (ih (lower p i) (lower_degree hi)).mul (hL i)
      rw [← raise_lower p i hi,degree_raise]
      simpa only [Function.comp_def,power_raise] using H
  | add _ _ h k => exact h.add k
  | scale c _ h => exact h.scale _

theorem poly_lift {d : ℕ} {f : Coord (n+1) → ℝ} (hf : Poly d f) :
    Poly d (f ∘ lift) := by
  apply pullback hf
  intro i
  cases i using Fin.lastCases with
  | cast j => simp_rw [lift_get]; exact Poly.coord j
  | last =>
    simp_rw [lift_last]
    exact (Poly.const _).sub (Poly.sum _ (F := fun j x => x j) fun j _ => Poly.coord j)

theorem poly_drop {d : ℕ} {f : Coord n → ℝ} (hf : Poly d f) :
    Poly d (f ∘ drop) := pullback hf (fun i => Poly.coord i.castSucc)

theorem congr_generator (u : Shape (n+1)) {f g : Coord (n+1) → ℝ} {d : ℕ}
    (hf : Poly d f) (hg : Poly d g) (h : ∀ z, Simplex z → f z = g z)
    {z : Coord (n+1)} (hz : Simplex z) :
    SimplexJacobi.generator u f z = SimplexJacobi.generator u g z := by
  rw [← poly_expansion u (preserves u hf) hz,← poly_expansion u (preserves u hg) hz]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [component_generator u τ hf,component_generator u τ hg]
  have e : component u τ f = component u τ g := by
    apply integral_congr_ae
    filter_upwards [SimplexJacobi.support u] with y hy
    rw [h _ hy]
  rw [e]

theorem restrict_generator (u : Shape (n+1)) {f : Coord (n+1) → ℝ} {d : ℕ}
    (hf : Poly d f) (hx : Simplex (lift x)) :
    generator u (f ∘ lift) x = SimplexJacobi.generator u f (lift x) := by
  rw [← congr_generator u (poly_drop (poly_lift hf)) hf
    (fun z hz => by simp [lift_drop hz.2]) hx,project,drop_lift]

theorem eigen (u : Shape (n+1)) (τ : Index n) (hx : Simplex (lift x)) :
    generator u (normalized u τ ∘ lift) x = -SimplexJacobi.loss u (degree τ) * normalized u τ (lift x) := by
  rw [restrict_generator u (normalized_poly u τ) hx,SimplexJacobi.eigen u τ hx]

end FlagAreas.Reduced
