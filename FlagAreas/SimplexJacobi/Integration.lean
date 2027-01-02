module

public import FlagAreas.SimplexJacobi.Beta

/-! Dirichlet probabilities by independent beta stick breaking. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}


def distLaw : {n : ℕ} → Shape (n+1) → Measure (Coord (n+1))
  | 0, _ => Measure.dirac 1
  | _+1, u => ((segmentLaw (first u) (last u)).prod (distLaw (rest u))).map splitPoint

instance probability (u : Shape (n+1)) : IsProbabilityMeasure (distLaw u) := by
  induction n with
  | zero => rw [distLaw];infer_instance
  | succ n ih =>
    have := segment_prob (first_pos u) (last_pos u)
    have := ih (rest u)
    rw [distLaw]
    exact (Measure.isProbabilityMeasure_map_iff split_meas.aemeasurable).mpr inferInstance

theorem segment_inside (a b : ℝ) : ∀ᵐ z ∂segmentLaw a b, z ∈ Ioo (0:ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

theorem interior (u : Shape (n+1)) : ∀ᵐ z ∂distLaw u, inside z := by
  induction n with
  | zero => simp [distLaw,inside]
  | succ n ih =>
    have := segment_prob (first_pos u) (last_pos u)
    rw [distLaw]
    apply (ae_map_iff split_meas.aemeasurable inside_meas).mpr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (segment_inside (first u) (last u)),
      Measure.quasiMeasurePreserving_snd.ae (ih (rest u))] with z hz hx
    exact split_inside hz hx

theorem support (u : Shape (n+1)) : ∀ᵐ z ∂distLaw u, Simplex z :=
  (interior u).mono fun _ hz => hz.simplex

def avg (u : Shape (n+1)) (F : Coord (n+1) → ℝ) := ∫ z, F z ∂distLaw u

theorem split_avg (u : Shape (n+2)) {F : Coord (n+2) → ℝ} (hF : Continuous F)
    (f : ℝ → ℝ) (g : Coord (n+1) → ℝ)
    (he : ∀ z x, z ∈ Ioo (0:ℝ) 1 → inside x → F (splitPoint (z,x)) = f z * g x) :
    avg u F = pair (first u) (last u) f / beta (first u) (last u) * avg (rest u) g := by
  have := segment_prob (first_pos u) (last_pos u)
  rw [avg,distLaw,integral_map split_meas.aemeasurable hF.aestronglyMeasurable,
    ← segment_pair (first_pos u) (last_pos u),avg,← integral_prod_mul f g]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (segment_inside (first u) (last u)),
    Measure.quasiMeasurePreserving_snd.ae (interior (rest u))] with z hz hx
  exact he _ _ hz hx

end FlagAreas.SimplexJacobi
