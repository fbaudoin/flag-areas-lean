module

public import FlagAreas.Planar.Limit
public import FlagAreas.Area.Transfer

/-! The planar winding in §5 is the Itô integral of the angular one-form. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Planar

open Lamperti Area
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ → Ω → Row n} {z : Row n} {s t T : ℝ} {a x : ℂ} {R : ℝ}

variable [IsProbabilityMeasure P]

theorem nonzero (p : Brownian P Z z) (i : Fin n) (hne : z i ≠ 0) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → Z t ω i ≠ 0 := by
  let y : Row 2 := fun _ => z i
  have hy : ∀ j, y j ≠ 0 := fun _ => hne
  obtain ⟨Q,ℱ,X,G,B,r,u,_,_,_,_,q,_⟩ := skew_brownian le_rfl hy
  obtain ⟨F,hF⟩ := (q.coordinate 0).version
  obtain ⟨H,hH⟩ := (p.coordinate i).version
  have h : ∀ᵐ γ ∂Measure.map F ((Q : Measure _).prod wiener), Brownian.safe γ := by
    rw [ae_map_iff hF.meas.aemeasurable Brownian.safe_meas]
    filter_upwards [hF.eq,(q.windings le_rfl hy).paths] with w hw hw' t j
    rw [hw]
    exact hw'.1 _ t.val_nonneg 0
  rw [(q.coordinate 0).path_law (p.coordinate i) hF hH,
    ae_map_iff hH.meas.aemeasurable Brownian.safe_meas] at h
  filter_upwards [h,hH.eq] with w hw he t ht
  simpa only [he,Real.coe_toNNReal _ ht,Brownian.pick] using hw t.toNNReal 0

def sums (M : Mesh T) (Z : ℝ → Ω → Row n) (i : Fin n) (N : ℕ) (ω : Ω) :=
  sum M (fun t => Z t ω i) N

theorem winding (p : Brownian P Z z) (i : Fin n) (hne : z i ≠ 0)
    (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (sums M Z i) atTop (fun ω => wind Z T ω i) := by
  have hm (t : ℝ) (ht : 0 ≤ t) (j : Fin n) : Measurable (fun ω => Z t ω j) :=
    (measurable_pi_apply j).comp (p.obs t ht)
  refine tendsto_of_agree (Z := fun k => total (k:ℝ) M Z i) ?_
    (fun k => error_limit p i ht M (by positivity)) ?_
  · intro k N
    have hu (j : ℕ) := hm _ (M.nonneg ht N j) i
    have hx : Measurable (sums M Z i N) := by
      unfold sums sum form
      exact Finset.measurable_fun_sum _ fun j _ =>
        Complex.continuous_im.measurable.comp
          (((hu (j+1)).sub (hu j)).mul (hu j).inv)
    have hz : Measurable (total (k:ℝ) M Z i N) := by
      unfold total errors
      exact Finset.measurable_fun_sum _ fun j _ =>
        step_meas p i (M.nonneg ht N j) (M.step ht N j) _
    have hy : Measurable (fun ω => wind Z T ω i) :=
      (show Measurable (fun v : State n => v i) by fun_prop).comp
        (wind_measurable T (fun s hs => hm s hs.1))
    exact measurableSet_eq_fun hz (hy.sub hx)
  filter_upwards [p.paths,nonzero p i hne] with ω hω hne'
  have hc := (continuous_apply i).comp_continuousOn hω.2
  filter_upwards [compare ht M hc hne'] with k hk
  filter_upwards [hk] with N hN
  change errors _ _ _ _ = increment (fun t => Z t ω i) (max T 0) - sum _ _ _
  simp only [Function.comp_def] at hN
  rw [max_eq_left ht,← hN,add_sub_cancel_left]

end FlagAreas.Planar
