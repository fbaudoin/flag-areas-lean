module

public import FlagAreas.Doob.Composition

/-! Marginalizing the independent conditional halves of a pinned loop. -/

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

variable [IsProbabilityMeasure R]

theorem disintegrate {A : Set (Pinned.Path n)} (hA : MeasurableSet A)
    {f : Point n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p * half R (endpoint t) p A ∂R.map (project ∘ endpoint t)) =
      ∫⁻ γ in A, f (project (endpoint t γ)) ∂R := by
  let F (p : Point n × Pinned.Path n) := A.indicator (fun _ => f p.1) p.2
  have hm := (project_meas n).comp (endpoint_meas (n := n) t)
  have hF : Measurable F := by
    have e : F = (Prod.snd ⁻¹' A).indicator (f ∘ Prod.fst) := by
      ext p
      by_cases h : p.2 ∈ A <;> simp [F,h]
    rw [e]
    exact (hf.comp measurable_fst).indicator (measurable_snd hA)
  have H := Measure.lintegral_compProd (μ := R.map (project ∘ endpoint t))
    (κ := half R (endpoint t)) hF
  unfold half at H
  rw [compProd_map_condDistrib hm.aemeasurable measurable_id.aemeasurable,
    lintegral_map hF (hm.prodMk measurable_id)] at H
  have he (p : Point n) : (∫⁻ γ, F (p,γ) ∂half R (endpoint t) p) =
      f p * half R (endpoint t) p A := lintegral_indicator_const (μ := half R (endpoint t) p) hA (f p)
  simp_rw [← he]
  refine H.symm.trans ?_
  rw [← lintegral_indicator hA]
  apply lintegral_congr
  intro γ
  by_cases h : γ ∈ A <;> simp [F,h]

theorem first [IsFiniteMeasure μ] (ref : Reference μ) (hn : 2 ≤ n) (hb : b ≠ 0)
    (ht : 0 < t) (hz : z ∈ regularSphere n) (p : Source b z R)
    {A : Set (Pinned.Path n)} (hA : MeasurableSet A) :
    join μ b t (masses z) R (endpoint t) {w | w.2.1 ∈ A} =
      (mass b t (masses z))⁻¹ * ∫⁻ γ in A, density b t (position t γ) z ∂R := by
  have hn' : 0 < n := by omega
  have := midpoint_prob ref hn hb ht hz (μ := μ)
  have he : {w : SamplePair n | w.2.1 ∈ A} = univ ×ˢ (A ×ˢ univ) := by ext;simp
  have hm := heat_meas hn' b t (masses z)
  have hk := Kernel.measurable_coe (half R (endpoint t)) hA
  rw [he,Pinned.join,Measure.compProd_apply_prod MeasurableSet.univ (hA.prod MeasurableSet.univ),
    Measure.restrict_univ,Pinned.midpoint,lintegral_smul_measure,mid]
  simp only [Kernel.prod_apply,Measure.prod_prod,measure_univ,mul_one,smul_eq_mul]
  congr 1
  have H := disintegrate (R := R) (t := t) hA hm
  erw [project_law ref hn hb ht hz (endpoint_meas t) (p.lifted ref t ht),
    lintegral_withDensity_eq_lintegral_mul _ hm (hm.mul hk)] at H
  erw [lintegral_withDensity_eq_lintegral_mul _ (hm.pow_const 2) hk]
  simp only [Pi.mul_apply,sq,mul_assoc]
  refine H.trans ?_
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae p.good,ae_restrict_of_ae (regular_ae p t)] with γ hg hw
  rw [symmetric hn hb ht hz hw]
  change _ = heat b t (masses z) (polar z (position t γ))
  rw [Surface.position_eq (nonzero hz) t hg,Surface.polar_vector (nonzero hz) (project (endpoint t γ)) hw]


def observed (t s : ℝ) (w : SamplePair n) (u : ℝ≥0) := loop t (min s u) w

theorem early [IsFiniteMeasure μ] (ref : Reference μ) (hn : 2 ≤ n) (hb : b ≠ 0)
    (ht : 0 < t) (hz : z ∈ regularSphere n) (p : Source b z R)
    (hs : 0 ≤ s) (hst : s ≤ t/2) {E : Set (ℝ≥0 → Row n)} (hE : MeasurableSet E) :
    bridge μ b t z R (observed (t/2) s ⁻¹' E) =
      (density b t z z)⁻¹ * ∫⁻ γ in history s ⁻¹' E, density b (t-s) (position s γ) z ∂R := by
  have he : observed (t/2) s ⁻¹' E =
      {w : SamplePair n | w.2.1 ∈ history s ⁻¹' E} := by
    ext w
    have H : observed (t/2) s w = history s w.2.1 := by
      funext u
      rw [observed,loop,ite_eq_left ((min_le_left _ _).trans hst)]
      rfl
    simp [H]
  have H := backward hn hb p hz hs (sub_nonneg.mpr hst) (half_pos ht) hE
  rw [add_sub_cancel,show t/2-s+t/2 = t-s by ring] at H
  have hd : mass b (t/2) (masses z) = density b t z z := by
    rw [Pinned.mass,add_halves,density,Surface.kernel,step_self (nonzero hz)]
  rw [he,bridge,first ref hn hb (half_pos ht) hz p (history_meas s hE),hd,H]

end FlagAreas.Doob
