module

public import FlagAreas.JacobiProcess.Tilt
public import FlagAreas.Gaussian.Fourier

/-! Path functionals of the radial process under Fourier tilts. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}


open scoped NNReal
open FlagAreas.Uniqueness
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m} {Y : ℝ → Ω → Coord (n+1)} {v : Coord (n+1)}
  {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
  {𝒢 : Filtration ℝ≥0 k} {Z : ℝ → Γ → Coord (n+1)}
  {μ : Measure (Coord (n+1))} {T : ℝ≥0}
open FlagAreas.Gaussian
variable {B : Cov (n+1)} {X : ℝ → Γ → Point n} {z : Point n}

abbrev Record (n : ℕ) := ℝ≥0 → Coord (n+1)

omit m in
theorem clip_meas (Y : ℝ → Ω → Coord (n+1)) (T : ℝ≥0) :
    Measurable[Gaussian.history Y T] (clip T Y) :=
  by let _ := Gaussian.history Y T; exact Measurable.of_eval fun t => past_meas Y (min t T).val_nonneg (min_le_right t T)

theorem functional (p : Change.Model P ℱ Y B v z.val) (hn : 2 ≤ n+1)
    (q : Motion Q 𝒢 X (shapes v) z) (T : ℝ≥0) {f : Record n → ℝ} (hf : Measurable f) :
    (∫ ω, f (clip T Y ω) * Real.exp (-(∫ s in (0:ℝ)..T, potential B v (Y s ω))) ∂P) =
      Real.exp (-(Change.exponent B v*T)) * radialWeight v z.val *
        ∫ ω, f (clip T (sped X) ω) / radialWeight v (sped X T ω) ∂Q := by
  let g (w : Record n) := f w / radialWeight v (w T)
  have hg : Measurable g := by unfold g radialWeight;fun_prop
  have hm : Measurable (clip T Y) := Measurable.of_eval fun r =>
    (p.radial _ (min r T).val_nonneg).mono (ℱ.le _) le_rfl
  have hq : Measurable (clip T (sped X)) := Measurable.of_eval fun r =>
    measurable_subtypeVal.comp (q.meas (by positivity : 0 ≤ 2*((min r T : ℝ≥0):ℝ)))
  have H := congrArg (fun μ : Measure (Record n) => ∫ w, g w ∂μ) (tilted_law p hn q T)
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable,
    integral_map hq.aemeasurable hg.aestronglyMeasurable] at H
  simp only [g,show ∀ ω, clip T Y ω T = Y T ω from fun ω => by simp [clip],
    show ∀ ω, clip T (sped X) ω T = sped X T ω from fun ω => by simp [clip]] at H
  rw [p.change (t := (T:ℝ)) T.val_nonneg (fun ω => f (clip T Y ω)),H]

theorem fourier_event (p : Change.Model P ℱ Y B v z.val) (hn : 2 ≤ n+1)
    (q : Motion Q 𝒢 X (shapes v) z) {A : ℝ → Ω → State (n+1)}
    (hi : InteriorPaths P Y A) (h : Gaussian.Formula B P Y A)
    (T : ℝ≥0) {E : Set (Record n)} (he : MeasurableSet E) :
    (∫ ω in clip T Y ⁻¹' E, Complex.exp (↑(∑ j, A T ω j * v j) * Complex.I) ∂P) =
      ↑(Real.exp (-(Change.exponent B v*T)) * radialWeight v z.val *
        ∫ ω, E.indicator (fun _ => (1:ℝ)) (clip T (sped X) ω) /
          radialWeight v (sped X T ω) ∂Q) := by
  let F (ω : Ω) := Complex.exp (↑(∑ j, A T ω j * v j) * Complex.I)
  have hF : Integrable F P := by
    have hm : Measurable F := by
      have := hi.angle T
      unfold F
      fun_prop
    exact (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (.of_forall fun ω => by simp [F,Complex.norm_exp])
  have hl := (Gaussian.history_le p.radial T).trans (ℱ.le T)
  have ha := clip_meas Y T he
  rw [← functional p hn q T (measurable_const.indicator he),← integral_complex_ofReal,
    ← setIntegral_condExp hl hF ha,← integral_indicator (hl _ ha)]
  apply integral_congr_ae
  filter_upwards [h T v,Gaussian.integrated (t := (T:ℝ)) hi B v T.val_nonneg] with ω hw hg
  by_cases hω : clip T Y ω ∈ E
  · rw [indicator_of_mem (show ω ∈ clip T Y ⁻¹' E from hω),indicator_of_mem hω,one_mul]
    exact hw.trans (by rw [← hg];rfl)
  rw [indicator_of_notMem (show ω ∉ clip T Y ⁻¹' E from hω),indicator_of_notMem hω,
    zero_mul,Complex.ofReal_zero]
open FlagAreas.Geometry
open scoped Matrix.Norms.Operator

def pivot (V : Frame (n+1)) (r : Fin (n+1)) : Point n :=
  ⟨weights V r,weights_mem V r,weights_sum V r⟩

theorem chart_fourier {U : ℝ → Ω → Frame (n+1)} {r : Fin (n+1)} {V : Frame (n+1)}
    {a : Coord (n+1)} (p : ChartModel P ℱ U r B a) (hn : 2 ≤ n+1)
    (hv : InChart V r) (h0 : ∀ᵐ ω ∂P, U 0 ω = V)
    (q : Motion Q 𝒢 X (shapes v) (pivot V r)) (T : ℝ≥0)
    {E : Set (Record n)} (he : MeasurableSet E) :
    (∫ ω in clip T (massPath (rowPath U r)) ⁻¹' E,
      Complex.exp (↑(∑ j, wind (rowPath U r) T ω j * v j) * Complex.I) ∂P) =
      ↑(Real.exp (-(Change.exponent B v*T)) * radialWeight v (weights V r) *
        ∫ ω, E.indicator (fun _ => (1:ℝ)) (clip T (sped X) ω) /
          radialWeight v (sped X T ω) ∂Q) :=
  fourier_event (z := pivot V r) (Change.chart_model p hv h0 v) hn q p.interior p.formula T he
end FlagAreas.JacobiProcess
