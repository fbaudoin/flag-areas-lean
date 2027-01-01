module

public import FlagAreas.Loop.Continuity

/-! Average densities over shrinking radial and angular balls. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Loop

open FlagAreas.Period ProbabilityTheory

variable {n : ℕ} {x y v : Coord n} {b t ε : ℝ}

open Metric

variable {μ : Measure (Coord n)}

def size (μ : Measure (Coord n)) (x : Coord n) (ε : ℝ) :=
  (law 0 μ).real (ball x ε) * volume.real (ball (0 : Coord n) ε)

theorem size_pos (ref : Reference μ) (hn : 0 < n) (hx : inside x) (hε : 0 < ε) :
    0 < size μ x ε := by
  let := ref.probability 0 hn
  have hp : 0 < law 0 μ (ball x ε) := by
    by_contra! h
    have H : ∀ᵐ y ∂law 0 μ, y ∉ ball x ε := ae_iff.mpr (by simpa only [not_not,ofPred_mem_eq] using nonpos_iff_eq_zero.mp h)
    obtain ⟨y,_,hy,h⟩ := ref.near hn 0 hx.simplex H hε
    exact hy h
  exact mul_pos (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _))
    (ENNReal.toReal_pos (measure_ball_pos volume _ hε).ne' (measure_ball_lt_top).ne)

theorem average_limit (ref : Reference μ) (hn : 0 < n) (hx : inside x)
    {f : Coord n × Coord n → ℝ} (hc : ContinuousOn f (domain n)) (hm : Measurable f) :
    Tendsto (fun ε => (∫ y in ball x ε, ∫ v in ball (0 : Coord n) ε, f (y,v)
      ∂volume ∂law 0 μ) / size μ x ε) (𝓝[>] 0) (𝓝 (f (x,0))) := by
  let := ref.probability 0 hn
  apply Metric.tendsto_nhds.mpr
  intro r hr
  obtain ⟨δ,hδ,H⟩ := Metric.continuousWithinAt_iff.mp
    (hc (x,0) hx) (r/2) (half_pos hr)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  let ν := ((law 0 μ).restrict (ball x ε)).prod (volume.restrict (ball (0 : Coord n) ε))
  have : IsFiniteMeasure (volume.restrict (ball (0 : Coord n) ε)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have he : ν.real univ = size μ x ε := by
    rw [show ν = _ from Measure.prod_restrict _ _,measureReal_restrict_apply_univ,measureReal_prod_prod]
    rfl
  have hg : ∀ᵐ p ∂ν, ‖f p - f (x,0)‖ ≤ r/2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae (ref.law_inside 0)),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_ball (x := x) (ε := ε))),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_ball (x := (0 : Coord n)) (ε := ε)))]
      with p hp ha hb
    rw [← dist_eq_norm]
    exact (H hp ((max_lt ha hb).trans hε.2)).le
  have hi := Integrable.of_bound (hm.sub measurable_const).aestronglyMeasurable _ hg
  have hf : Integrable f ν := by simpa using hi.add (integrable_const (f (x,0)))
  have hb := norm_integral_le_of_norm_le_const hg
  rw [integral_sub hf (integrable_const _),integral_const,he,smul_eq_mul] at hb
  have hs := size_pos ref hn hx hε.1
  change dist ((_ : ℝ) / size μ x ε) _ < r
  rw [← integral_prod f hf,Real.dist_eq,div_sub' hs.ne',abs_div,abs_of_pos hs,div_lt_iff₀ hs]
  exact hb.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hr) hs)

end FlagAreas.Loop
