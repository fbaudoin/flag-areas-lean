module

public import FlagAreas.JacobiProcess.Moments

/-! Radial endpoint laws exist from every starting point of the closed simplex. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}


def radial (v x : Coord (n+1)) (t : ℝ) : ProbabilityMeasure (Coord (n+1)) :=
  ⟨transition (shapes v) (2*t) x,inferInstance⟩

theorem gain_shapes (v : Coord (n+1)) (p : Index (n+1)) (i : Fin (n+1)) :
    2 * SimplexJacobi.gain (shapes v) p i = gain v p i := by
  simp only [SimplexJacobi.gain,shapes,gain]
  ring

theorem radial_rhs (v : Coord (n+1)) (hx : Simplex x) (t : ℝ) (p : Index (n+1)) :
    rhs v 0 (moments (radial v x)) p t =
      ↑((∫ z, SimplexJacobi.generator (shapes v) (power p) z ∂transition (shapes v) (2*t) x) * 2) := by
  have H (l : Index (n+1)) :=
    compact_int (Poly.mon l le_rfl).continuous (support (shapes v) hx (2*t))
  simp_rw [SimplexJacobi.on_power]
  rw [integral_sub (integrable_finsetSum _ (fun i _ => (H (lower p i)).const_mul _))
    ((H p).const_mul _),integral_finsetSum _ (fun i _ => (H (lower p i)).const_mul _)]
  simp only [rhs,moments,radial,ProbabilityMeasure.coe_mk,zero_add,integral_const_mul,← gain_shapes,← loss_shapes,
    sub_mul,Finset.sum_mul,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_mul]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  ring

theorem radial_law (v : Coord (n+1)) (hx : Simplex x) : JacobiLaw v x (radial v x) := by
  refine ⟨fun t _ => support _ hx _,⟨?_,?_⟩⟩
  · intro p t ht
    have H := backward (shapes v) hx (show 0 ≤ 2*t by positivity) (Poly.mon p le_rfl)
    have E := H.comp t (((hasDerivAt_id' t).const_mul 2).hasDerivWithinAt)
      (show MapsTo (fun s => 2*s) (Ici 0) (Ici 0) from fun s hs => mul_nonneg (by norm_num) hs)
    rw [radial_rhs v hx]
    unfold moments radial
    simpa only [mul_one,moments,radial,ProbabilityMeasure.coe_mk,Function.comp_def,Complex.ofRealCLM_apply] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t E
  · intro p
    simp [moments,radial]

theorem identify {v : Coord (n+1)} {Q : ℝ → ProbabilityMeasure (Coord (n+1))}
    (h : JacobiLaw v x Q) (hx : Simplex x) (ht : 0 ≤ t) :
    (Q t : Measure _) = transition (shapes v) (2*t) x :=
  congrArg Subtype.val (h.unique (radial_law v hx) ht)

end FlagAreas.JacobiProcess
