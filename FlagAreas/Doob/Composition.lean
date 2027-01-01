module

public import FlagAreas.Doob.Angles
public import FlagAreas.Doob.Markov

/-! Pointwise convolution for the normalized Berger heat kernel. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Doob

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}

theorem positive_part (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    {x y : Coord n} (hx : inside x) (hy : inside y) (v : Coord n) :
    0 ≤ Period.kernel b t x y v :=
  (pointwise hn hb ht hx hy v).tsum_eq ▸
    tsum_nonneg (fun _ => turns_nonneg hn hb ht hx hy _)

theorem angular (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hs : 0 < s)
    (hz : z ∈ regularSphere n) (hy : y ∈ regularSphere n)
    {x : Coord n} (hx : inside x) :
    0 ≤ (middle b t s (masses z) (masses y) (step z y) x).re ∧
    (∫⁻ v : Coord n, Pinned.density b t (masses z) (x,v) *
      density b s (vector z (x,wrap v)) y) =
      ENNReal.ofReal (middle b t s (masses z) (masses y) (step z y) x).re := by
  have H := middle_int hn hb ht hs hz hy hx (step z y)
  rw [middle,← RCLike.re_to_complex,← integral_re H]
  have hp (v : Coord n) : 0 ≤ RCLike.re ((turns b t (masses z) x v : ℂ) *
      wrapped b s x (masses y) (wrap (step z y-v))) := by
    rw [RCLike.re_to_complex,Complex.re_ofReal_mul]
    exact mul_nonneg (turns_nonneg hn hb ht hz hx _) (positive_part hn hb hs hx hy _)
  refine ⟨integral_nonneg hp,?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal H.re (.of_forall hp)]
  apply lintegral_congr
  intro v
  rw [onward hz hy hx,Pinned.density,← ENNReal.ofReal_mul (turns_nonneg hn hb ht hz hx _),
    RCLike.re_to_complex,Complex.re_ofReal_mul]
  rfl

theorem right_meas (hn : 0 < n) (b t : ℝ) (y : Row n) :
    Measurable (fun z => density b t z y) :=
  (density_meas hn b t).of_uncurry_right

theorem left_meas (hn : 0 < n) (b t : ℝ) (z : Row n) :
    Measurable (density b t z) :=
  (density_meas hn b t).of_uncurry_left


theorem convolution (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hs : 0 < s)
    (hz : z ∈ regularSphere n) (hy : y ∈ regularSphere n) :
    (∫⁻ w, density b s w y ∂transition b t z) = density b (t+s) z y := by
  have hn' : 0 < n := by omega
  obtain ⟨μ,hμ,ref⟩ := reference_exists hn'
  obtain ⟨Q,hQ⟩ := source_exists hn hb hz.2 (nonzero hz)
  have he : (Q : Measure _).map (position t) =
      ((Q : Measure _).map (endpoint t)).map (vector z ∘ project) := by
    rw [Measure.map_map ((Surface.vector_cont z).measurable.comp (project_meas n)) (endpoint_meas t)]
    exact Measure.map_congr (hQ.good.mono fun _ h => Surface.position_eq (nonzero hz) t h)
  have hm : Measurable (Pinned.density b t (masses z)) :=
    (turns_meas hn' b t measurable_const measurable_fst measurable_snd).ennreal_ofReal
  have hv := (Surface.vector_cont z).measurable.comp (project_meas n)
  have hr := right_meas hn' b s y
  erw [← law hn hb ht.le hz hQ,he,hQ.lifted ref t ht,lintegral_map hr hv,
    lintegral_withDensity_eq_lintegral_mul _ hm (hr.comp hv),
    lintegral_prod _ (hm.mul (hr.comp hv)).aemeasurable]
  have H := middle_integral ref hn hb ht hs hz hy (step z y)
  unfold density Surface.kernel Period.kernel
  rw [← H.2,← RCLike.re_to_complex,← integral_re H.1,
    ofReal_integral_eq_lintegral_ofReal H.1.re
      ((ref.law_inside 0).mono fun _ hx => (angular hn hb ht hs hz hy hx).1)]
  apply lintegral_congr_ae
  filter_upwards [ref.law_inside 0] with x hx
  exact angular hn hb ht hs hz hy hx |>.2


theorem backward [IsProbabilityMeasure R] (hn : 2 ≤ n) (hb : b ≠ 0)
    (p : Source b z R) (hy : y ∈ regularSphere n) (hs : 0 ≤ s)
    (ht : 0 ≤ t) {u : ℝ} (hu : 0 < u) {E : Set (ℝ≥0 → Row n)} (hE : MeasurableSet E) :
    (∫⁻ γ in history s ⁻¹' E, density b u (position (s+t) γ) y ∂R) =
      ∫⁻ γ in history s ⁻¹' E, density b (t+u) (position s γ) y ∂R := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  have hn' : 0 < n := by omega
  have hm := right_meas hn' b u y
  have H := path_markov hn hb p hs ht.le hE
  rw [← lintegral_map hm (pos_meas (s+t)),H,
    ← lintegral_map (right_meas hn' b (t+u) y) (pos_meas s)]
  erw [Measure.lintegral_bind (stepKernel hn b t).aemeasurable hm.aemeasurable]
  apply lintegral_congr_ae
  have ha : ∀ᵐ w ∂(R.restrict (history s ⁻¹' E)).map (position s), w ∈ regularSphere n :=
    (ae_map_iff (pos_meas s).aemeasurable regular_meas).mpr
      (ae_restrict_of_ae (regular_ae p s))
  exact ha.mono fun _ hw => convolution hn hb ht hu hw hy

end FlagAreas.Doob
