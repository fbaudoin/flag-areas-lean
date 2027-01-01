module

public import FlagAreas.Simplex.Strict

/-! Identification of the continuous Jacobi kernel at time 2t. -/

open Filter Topology MeasureTheory Set Real
open FlagAreas.Endpoint

@[expose] public noncomputable section

namespace FlagAreas.Dirichlet

variable {n : ℕ}

variable {u x y : Coord n} {Q : ℝ → ProbabilityMeasure (Coord n)} {t : ℝ}
    {μ : Measure (Coord n)}

def q (u : Coord n) (Q : ℝ → ProbabilityMeasure (Coord n)) (t : ℝ) :=
  {z | Simplex z}.indicator (heat u Q t)

theorem q_eq (u : Coord n) (Q : ℝ → ProbabilityMeasure (Coord n)) (t : ℝ)
    (hy : Simplex y) : q u Q t y = heat u Q t y := indicator_of_mem hy _

theorem q_cont (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (ht : 0 < t) :
    ContinuousOn (q u Q t) {z | Simplex z} :=
  (heat_cont h hn hx ht).congr fun _z hz => q_eq _ _ _ hz

theorem q_meas (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (ht : 0 < t) :
    Measurable (q u Q t) := by
  apply measurable_of_restrict_of_restrict_compl simplex_meas
  · exact (continuousOn_iff_continuous_domRestrict.mp (q_cont h hn hx ht)).measurable
  · have he : ({z : Coord n | Simplex z}ᶜ : Set (Coord n)).domRestrict (q u Q t) = fun _ => 0 :=
      funext fun z => indicator_of_notMem z.property _
    rw [he]
    exact measurable_const

theorem q_pos (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (ht : 0 < t)
    (hy : Simplex y) : 0 < q u Q t y := by
  rw [q_eq _ _ _ hy]
  exact heat_pos h hn hx hy ht

theorem q_bound (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (ht : 0 < t)
    (hy : Simplex y) : ‖q u Q t y‖ ≤ cost u t + 1 := by
  have E := heat_error h hn hx hy ht 0
  rw [approx_zero y h hn ht.le,tailBound,Nat.cast_zero,zero_add,div_one,Real.dist_eq] at E
  rw [Real.norm_of_nonneg (q_pos h hn hx ht hy).le,q_eq _ _ _ hy]
  linarith [(abs_le.mp E).2]

theorem q_integrable (ref : Reference μ) (h : JacobiLaw u x Q) (hn : 0 < n)
    (hx : Simplex x) (ht : 0 < t) : Integrable (q u Q t) (law u μ) := by
  have := ref.probability u hn
  exact (integrable_const (cost u t + 1)).mono' (q_meas h hn hx ht).aestronglyMeasurable
    ((ref.law_inside u).mono fun _ hz => q_bound h hn hx ht hz.simplex)

theorem q_moment (ref : Reference μ) (h : JacobiLaw u x Q) (hn : 0 < n)
    (hx : Simplex x) (ht : 0 < t) (k : Index n) :
    (∫ y, q u Q t y * power k y ∂law u μ) = ∫ y, power k y ∂(Q t : Measure (Coord n)) := by
  have := ref.probability u hn
  refine tendsto_nhds_unique ?_ (smooth_limit u k ref hn (h.support t ht.le))
  apply tendsto_integral_of_dominated_convergence (fun _ => cost u t + 1 + cost u t)
  · intro d
    exact ((smooth_cont u d (h.support t ht.le)).mul
      (show Continuous (power k) by unfold power; fun_prop)).measurable.aestronglyMeasurable
  · exact integrable_const _
  · intro d
    filter_upwards [ref.law_inside u] with z hz
    have H := heat_error h hn hx hz.simplex ht d
    rw [← approx_eq z d h ht.le,norm_mul,Real.norm_of_nonneg (power_bound z k hz.simplex).1]
    apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (power_bound z k hz.simplex).2)
    have hq := q_bound h hn hx ht hz.simplex
    rw [q_eq _ _ _ hz.simplex] at hq
    have hc : tailBound (cost u t) d ≤ cost u t :=
      div_le_self (cost_nonneg u t) (by simp)
    rw [← dist_zero_left]
    apply le_trans (dist_triangle _ (heat u Q t z) _)
    rw [dist_zero_left]
    exact add_le_add hq (H.trans hc)
  · filter_upwards [ref.law_inside u] with z hz
    rw [q_eq _ _ _ hz.simplex]
    exact ((uniform_heat h hn hx ht).tendsto_at hz.simplex).mul_const _


theorem q_event (ref : Reference μ) (h : JacobiLaw u x Q) (hn : 0 < n)
    (hx : Simplex x) (ht : 0 < t) {s : Set (Coord n)} (hs : MeasurableSet s) :
    (∫ y in s, q u Q t y ∂law u μ) = (Q t : Measure (Coord n)).real s := by
  have F := weighted_functional measurable_id
    ((ref.law_inside u).mono fun _ hz => hz.simplex)
    ((q_integrable ref h hn hx ht).ofReal (𝕜 := ℂ))
  change Functional (weighted (law u μ) id (fun z => (q u Q t z : ℂ))) at F
  have G := weighted_functional measurable_id (h.support t ht.le) (integrable_const (1:ℂ))
  have E := F.ext_event G (fun k => by
    simp only [weighted,id_eq,one_mul,← Complex.ofReal_mul,integral_complex_ofReal,
      q_moment ref h hn hx ht]) hs
  rw [weighted_event measurable_id hs,weighted_event measurable_id hs] at E
  simpa [integral_complex_ofReal] using E

theorem q_density (ref : Reference μ) (h : JacobiLaw u x Q) (hn : 0 < n)
    (hx : Simplex x) (ht : 0 < t) :
    (Q t : Measure (Coord n)) =
      (law u μ).withDensity (fun y => ENNReal.ofReal (q u Q t y)) := by
  ext s hs
  rw [withDensity_apply _ hs,← ofReal_integral_eq_lintegral_ofReal
    (q_integrable ref h hn hx ht).integrableOn, q_event ref h hn hx ht hs,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ae_restrict_of_ae ((ref.law_inside u).mono fun _ hz =>
    (q_pos h hn hx ht hz.simplex).le)


def pdf (u : Coord n) (Q : ℝ → ProbabilityMeasure (Coord n)) (t : ℝ) (z : Coord n) :=
  weight u z * q u Q t z

theorem pdf_meas (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (ht : 0 < t) :
    Measurable (pdf u Q t) := (weight_meas u).mul (q_meas h hn hx ht)

theorem pdf_pos (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (ht : 0 < t)
    (hy : inside y) : 0 < pdf u Q t y :=
  mul_pos (weight_pos u hn hy) (q_pos h hn hx ht hy.simplex)

theorem pdf_cont (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (ht : 0 < t) :
    ContinuousOn (pdf u Q t) {z | inside z} := by
  apply ContinuousOn.mul _ ((q_cont h hn hx ht).mono (fun _ hz => inside.simplex hz))
  unfold weight mon
  apply ContinuousOn.div_const
  exact continuousOn_finsetProd _ fun j _ =>
    (continuous_apply j).continuousOn.rpow_const (fun z hz => Or.inl ((show inside z from hz).1 j).ne')

theorem pdf_density (ref : Reference μ) (h : JacobiLaw u x Q) (hn : 0 < n)
    (hx : Simplex x) (ht : 0 < t) :
    (Q t : Measure (Coord n)) = μ.withDensity (fun y => ENNReal.ofReal (pdf u Q t y)) := by
  rw [q_density ref h hn hx ht,law,← withDensity_mul μ (weight_meas u).ennreal_ofReal
    (q_meas h hn hx ht).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [ref.support] with z hz
  rw [Pi.mul_apply,pdf,ENNReal.ofReal_mul (weight_pos u hn hz).le]


theorem law_inside {v : Coord n} {R : ℝ → ProbabilityMeasure (Coord n)}
    (g : JacobiLaw v x R) (hn : 0 < n) (hx : Simplex x) (ht : 0 < t) :
    ∀ᵐ z ∂(R t : Measure (Coord n)), inside z := by
  obtain ⟨ν,_,ref⟩ := reference_exists hn
  rw [pdf_density ref g hn hx ht]
  exact (withDensity_absolutelyContinuous _ _).ae_le ref.support

theorem density_ratio {v : Coord n} {R : ℝ → ProbabilityMeasure (Coord n)}
    (h : JacobiLaw u x Q) (g : JacobiLaw v x R) (hn : 0 < n) (hx : Simplex x) (ht : 0 < t) :
    density (Q t) (R t) =ᵐ[(R t : Measure (Coord n))]
      fun y => pdf u Q t y / pdf v R t y := by
  obtain ⟨ν,_,ref⟩ := reference_exists hn
  let f (z : Coord n) := pdf u Q t z / pdf v R t z
  have hm : Measurable f := (pdf_meas h hn hx ht).div (pdf_meas g hn hx ht)
  have he : (Q t : Measure (Coord n)) =
      (R t : Measure (Coord n)).withDensity (fun z => ENNReal.ofReal (f z)) := by
    rw [pdf_density ref h hn hx ht,pdf_density ref g hn hx ht,
      ← withDensity_mul ν (pdf_meas g hn hx ht).ennreal_ofReal hm.ennreal_ofReal]
    apply withDensity_congr_ae
    filter_upwards [ref.support] with z hz
    have hg := pdf_pos g hn hx ht hz
    rw [Pi.mul_apply,← ENNReal.ofReal_mul hg.le]
    unfold f
    rw [mul_div_cancel₀ _ hg.ne']
  unfold density
  rw [he]
  filter_upwards [Measure.rnDeriv_withDensity (R t : Measure (Coord n)) hm.ennreal_ofReal,
    law_inside g hn hx ht] with z hz hi
  rw [hz,ENNReal.toReal_ofReal (div_pos (pdf_pos h hn hx ht hi) (pdf_pos g hn hx ht hi)).le]

end FlagAreas.Dirichlet
