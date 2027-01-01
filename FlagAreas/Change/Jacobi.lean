module

public import FlagAreas.Change.Horizon
public import FlagAreas.Berger.Existence

/-! Identification of the tilted marginals with the shifted Jacobi probabilities. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Gaussian
open FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Patching
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Change

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t T : ℝ} {Y : ℝ → Ω → Coord n}
    {u x : Coord n} {B : Cov n} {E : Set Ω} {k : Index n}

variable [IsProbabilityMeasure P]

namespace Model

variable (p : Model P ℱ Y B u x)
include p

theorem recurrence : Jacobi u x (transformed P B u x Y univ) := by
  constructor
  · have H : System u (exponent B u) (momentOn P Y (damping B u Y) u univ) := by
      intro k t ht
      have h := (p.test k).dynkin (p.bounded u (exponent B u) k) t ht
      have hi (i : Fin n) (_ : i ∈ Finset.univ) :=
        (p.toPaths.integrable u (lower k i) ht).mul_const (↑(gain u k i) : ℂ)
      unfold action rhs at h
      rw [integral_sub (integrable_finsetSum _ hi)
        ((p.toPaths.integrable u k ht).mul_const _),integral_finsetSum _ hi] at h
      simp only [integral_mul_const] at h
      unfold rhs momentOn
      simpa only [Measure.restrict_univ] using h
    simpa only [sub_self] using! H.shift (exponent B u) (radialWeight u x : ℂ)⁻¹
  intro k
  rw [p.transformed_eq k le_rfl,Measure.restrict_univ]
  refine Eq.trans (integral_congr_ae (g := fun _ => (power k x:ℂ)) ?_) (by simp)
  filter_upwards [p.at_zero,p.start] with ω hw he
  simp [hw,he]

theorem marginal : ∃ Q : ℝ → ProbabilityMeasure (Coord n), JacobiLaw u x Q ∧
    ∀ t, 0 ≤ t → (tilted P B u x Y t).map (Y t) = (Q t : Measure (Coord n)) := by
  let Q (t : ℝ) : ProbabilityMeasure (Coord n) :=
    ⟨(tilted P B u x Y (max t 0)).map (Y (max t 0)),by
      have := p.probability (le_max_right t 0)
      exact (Measure.isProbabilityMeasure_map_iff
        ((p.radial _ (le_max_right t 0)).mono (ℱ.le _) le_rfl).aemeasurable).mpr inferInstance⟩
  have H (t : ℝ) (ht : 0 ≤ t) : (tilted P B u x Y t).map (Y t) = (Q t : Measure (Coord n)) := by
    simp [Q,max_eq_left ht]
  refine ⟨Q,⟨?_,p.recurrence.congr ?_⟩,H⟩
  · intro t ht
    rw [← H t ht,ae_map_iff ((p.radial t ht).mono (ℱ.le _) le_rfl).aemeasurable simplex_meas]
    exact (p.equivalent ht).1.ae_le (p.simplex.mono fun _ hw => hw t ht)
  intro t ht k
  have hu : MeasurableSet[ℱ t.toNNReal] univ := by let _ := ℱ t.toNNReal;exact .univ
  rw [moments,← H t ht,integral_map ((p.radial t ht).mono (ℱ.le _) le_rfl).aemeasurable
    (show Continuous (power k) by unfold power;fun_prop).aestronglyMeasurable,
    ← integral_complex_ofReal,← p.shifted ht hu le_rfl le_rfl k,Measure.restrict_univ]

theorem identify {Q : ℝ → ProbabilityMeasure (Coord n)} (h : JacobiLaw u x Q)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    (tilted P B u x Y T).map (Y t) = (Q t : Measure (Coord n)) := by
  obtain ⟨R,hR,he⟩ := p.marginal
  rw [← hR.unique h ht,← he t ht]
  ext A hA
  have hm := (p.radial t ht).mono (ℱ.le _) le_rfl
  rw [Measure.map_apply hm hA,Measure.map_apply hm hA,
    p.measure (ht.trans htT) (hm hA),p.measure ht (hm hA),p.conserve ht htT (p.radial t ht hA)]

end Model

end FlagAreas.Change
