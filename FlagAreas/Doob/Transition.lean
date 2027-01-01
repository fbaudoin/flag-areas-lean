module

public import FlagAreas.Surface.Main
public import FlagAreas.Berger.Average

/-! A measurable transition law for the regular part of the Berger sphere. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Doob

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

theorem normalized_prob (hn : 0 < n) : IsProbabilityMeasure (normalized n) :=
  (Measure.isProbabilityMeasure_map_iff Surface.row_meas.aemeasurable).mpr (Surface.probability hn)

theorem regular_meas : MeasurableSet (regularSphere n) :=
  inside_meas.preimage (show Continuous (masses (n := n)) by unfold masses;fun_prop).measurable

theorem nonzero (hz : z ∈ regularSphere n) : ∀ i, z i ≠ 0 := by
  intro i hi
  have H := hz.1 i
  simp [masses,hi] at H

theorem pos_meas (t : ℝ) : Measurable (position (n := n) t) :=
  (ContinuousMap.measurable_eval (Y := Row n × State n) t).fst

theorem regular_ae (p : Source b z R) (t : ℝ) :
    ∀ᵐ γ ∂R, position t γ ∈ regularSphere n :=
  p.good.mono fun _ h => ⟨fun i => pow_pos (norm_pos_iff.mpr (h.2.2 t i)) _,(h.2.1 t).1⟩

def density (b t : ℝ) (z w : Row n) := ENNReal.ofReal (Surface.kernel b t z w)

theorem density_meas (hn : 0 < n) (b t : ℝ) :
    Measurable (Function.uncurry (density (n := n) b t)) := by
  have hm : Measurable (masses (n := n)) := (show Continuous (masses (n := n)) by
    unfold masses;fun_prop).measurable
  have hs : Measurable (fun p : Row n × Row n => step p.1 p.2) :=
    Measurable.of_eval fun i => measurable_const.mul
      (show Measurable (fun p : Row n × Row n => p.2 i / p.1 i) by fun_prop).carg
  refine Measurable.ennreal_ofReal (Complex.continuous_re.measurable.comp
    (Measurable.tsum (f := fun k (p : Row n × Row n) =>
      coefficient b t (masses p.1) (masses p.2) k * mFourier (-k) (wrap (step p.1 p.2)))
        fun k => ?_))
  exact (coeff_meas hn b t (hm.comp measurable_fst) (hm.comp measurable_snd) k).mul
    ((mFourier (-k)).continuous.measurable.comp ((wrap_cont n).measurable.comp hs))

open Classical in
def transition (b t : ℝ) (z : Row n) : Measure (Row n) :=
  if 0 < t ∧ z ∈ regularSphere n then (normalized n).withDensity (density b t z)
  else Measure.dirac z

theorem transition_meas (hn : 0 < n) (b t : ℝ) :
    Measurable (transition (n := n) b t) := by
  classical
  have := normalized_prob hn
  refine Measurable.ite (show MeasurableSet {z : Row n | 0 < t ∧ z ∈ regularSphere n} by by_cases ht : 0 < t <;> simp [ht,regular_meas]) ?_
    Measure.measurable_dirac
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  simp only [withDensity_apply _ hE]
  exact (density_meas hn b t).lintegral_prod_right'

theorem law [IsProbabilityMeasure R] (hn : 2 ≤ n) (hb : b ≠ 0)
    (ht : 0 ≤ t) (hz : z ∈ regularSphere n) (p : Source b z R) :
    R.map (position t) = transition b t z := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [transition,ite_eq_right (by simp)]
    have he : position 0 =ᵐ[R] fun _ => z := p.good.mono fun γ h => congrArg Prod.fst h.1
    rw [Measure.map_congr he,Measure.map_const,measure_univ,one_smul]
  rw [transition,ite_eq_left ⟨ht,hz⟩]
  exact Surface.transition hn hb ht hz.2 (nonzero hz) p


theorem probability (hn : 2 ≤ n) (hb : b ≠ 0) (t : ℝ) (z : Row n) :
    IsProbabilityMeasure (transition b t z) := by
  by_cases h : 0 < t ∧ z ∈ regularSphere n
  · obtain ⟨Q,hQ⟩ := source_exists hn hb h.2.2 (nonzero h.2)
    rw [← law hn hb h.1.le h.2 hQ]
    exact (Measure.isProbabilityMeasure_map_iff (pos_meas t).aemeasurable).mpr inferInstance
  rw [transition,ite_eq_right h]
  infer_instance

theorem support (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 ≤ t) (hz : z ∈ regularSphere n) :
    ∀ᵐ w ∂transition b t z, w ∈ regularSphere n := by
  obtain ⟨Q,hQ⟩ := source_exists hn hb hz.2 (nonzero hz)
  rw [← law hn hb ht hz hQ]
  apply (ae_map_iff (pos_meas t).aemeasurable regular_meas).mpr
  exact regular_ae hQ t

end FlagAreas.Doob
