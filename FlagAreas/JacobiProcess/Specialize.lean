module

public import FlagAreas.SimplexJacobi.Expansion
public import FlagAreas.Koornwinder.Expansion

/-! The radial parameters and the matrix time convention. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}


def shapes (v : Coord n) : Shape n := fun i => ⟨1 + |v i|,by positivity⟩

theorem sum_shapes (v : Coord n) : SimplexJacobi.sum (shapes v) = total (params v) := by
  simp [SimplexJacobi.sum,shapes,total,params,Finset.sum_add_distrib]

theorem loss_shapes (v : Coord n) (d : ℕ) :
    2 * SimplexJacobi.loss (shapes v) d = loss v d := by
  rw [SimplexJacobi.loss,sum_shapes,loss_total]
  ring

theorem last_shapes (v : Coord (n+2)) :
    SimplexJacobi.last (shapes v) = Koornwinder.last v := sum_shapes (rest v)

theorem shift_shapes (v : Coord (n+2)) (d : ℕ) :
    SimplexJacobi.shift (shapes v) d = Koornwinder.shift v d := by
  rw [SimplexJacobi.shift,Koornwinder.shift,last_shapes]

theorem raw_shapes (v : Coord (n+1)) (τ : Index n) (x : Coord (n+1)) :
    SimplexJacobi.raw (shapes v) τ x = Koornwinder.raw v τ x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [SimplexJacobi.raw,Koornwinder.raw,shift_shapes,show rest (shapes v) = shapes (rest v) from rfl,ih]
    rfl

theorem norm_shapes (v : Coord (n+1)) (τ : Index n) :
    SimplexJacobi.normSq (shapes v) τ = Koornwinder.normSq v τ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [SimplexJacobi.normSq,Koornwinder.normSq,shift_shapes,last_shapes,
      show rest (shapes v) = shapes (rest v) from rfl,ih]
    rfl

theorem normalized_shapes (v : Coord (n+1)) (τ : Index n) (x : Coord (n+1)) :
    SimplexJacobi.normalized (shapes v) τ x = Koornwinder.normalized v τ x := by
  rw [SimplexJacobi.normalized,Koornwinder.normalized,raw_shapes,norm_shapes]

theorem matrix_time (v : Coord (n+1)) (hn : 0 < n) (hx : Simplex x) (hy : Simplex y)
    (ht : 0 < t) :
    SimplexJacobi.transition (shapes v) x y (2*t) = Spectral.transition v x y t := by
  refine (SimplexJacobi.transition_series (shapes v) hx hy (by positivity : 0 < 2*t)).unique ?_
  apply (Koornwinder.transition_series hn v hx hy ht).congr_fun
  intro τ
  rw [SimplexJacobi.mode,Koornwinder.mode,normalized_shapes,normalized_shapes,← loss_shapes]
  ring_nf


theorem mass_shapes (v : Coord (n+1)) (p : Index (n+1)) :
    SimplexJacobi.mass (shapes v) p = Dirichlet.mass v p := by
  induction p using (measure degree).wf.induction with
  | h p ih =>
    by_cases h : p = 0
    · rw [h,SimplexJacobi.mass_zero,mass_zero v (Nat.succ_pos n)]
    obtain ⟨i,hi⟩ : ∃ i, p i ≠ 0 := by
      by_contra! he
      exact h (funext he)
    rw [← raise_lower p i hi,SimplexJacobi.mass_raise,mass_raise,
      ih _ (lower_degree hi),sum_shapes,shift_total]
    rfl

theorem law_shapes (v : Coord (n+1)) {μ : Measure (Coord (n+1))} (h : Reference μ) :
    SimplexJacobi.distLaw (shapes v) = Dirichlet.law v μ := by
  have := h.probability v (Nat.succ_pos n)
  have he (k : Index (n+1)) :
      weighted (SimplexJacobi.distLaw (shapes v)) id (fun _ => 1) (power k) =
        weighted (Dirichlet.law v μ) id (fun _ => 1) (power k) := by
    have H := (SimplexJacobi.moment (shapes v) k).trans
      ((mass_shapes v k).trans (h.moment v k (Nat.succ_pos n)).symm)
    simpa [weighted,integral_complex_ofReal,SimplexJacobi.avg] using H
  have F := weighted_functional measurable_id (SimplexJacobi.support (shapes v)) (integrable_const (1:ℂ))
  have G := weighted_functional measurable_id ((h.law_inside v).mono fun _ hz => hz.simplex)
    (integrable_const (1:ℂ))
  ext s hs
  have E := F.ext_event G he hs
  rw [weighted_event measurable_id hs,weighted_event measurable_id hs] at E
  have H : (SimplexJacobi.distLaw (shapes v)).real s = (Dirichlet.law v μ).real s := by
    simpa using E
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ s) (measure_ne_top _ s)).mp H

theorem density_shapes {v : Coord (n+1)} {Q : ℝ → ProbabilityMeasure (Coord (n+1))}
    (h : JacobiLaw v x Q) (hn : 0 < n) (hx : Simplex x) (ht : 0 < t) :
    (Q t : Measure _) = (SimplexJacobi.distLaw (shapes v)).withDensity
      (fun z => ENNReal.ofReal (SimplexJacobi.transition (shapes v) x z (2*t))) := by
  rw [q_density (Koornwinder.reference n) h (Nat.succ_pos n) hx ht,
    ← law_shapes v (Koornwinder.reference n)]
  apply withDensity_congr_ae
  filter_upwards [SimplexJacobi.support (shapes v)] with z hz
  rw [Spectral.expansion h (Nat.succ_pos n) hx hz ht,matrix_time v hn hx hz ht]

end FlagAreas.JacobiProcess
