module

public import FlagAreas.Gaussian.Compare

/-! Propagation of the tilted moment identities after a past event. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching FlagAreas.Geometry FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n} {Z : ℝ → Ω → ℂ}
    {D : Directions n} {B : Cov n} {r : Fin n} {V : Frame n} {U : ℝ → Ω → Frame n}
    {u : Coord n} {b : ℝ} {k : Index n}
    {W : ℝ → Ω → ℂ} {E : Set Ω}

def momentOn (P : Measure Ω) (Y : ℝ → Ω → Coord n) (Z : ℝ → Ω → ℂ)
    (u : Coord n) (E : Set Ω) (k : Index n) (t : ℝ) :=
  ∫ x in E, basis u Y Z k t x ∂P

def Match (P : Measure Ω) (Y : ℝ → Ω → Coord n) (Z W : ℝ → Ω → ℂ)
    (u : Coord n) (E : Set Ω) (t : ℝ) : Prop :=
  ∀ k, momentOn P Y Z u E k t = momentOn P Y W u E k t

variable [IsProbabilityMeasure P]

theorem Paths.integrable (p : Paths P ℱ Y Z) (u : Coord n) (k : Index n) (ht : 0 ≤ t) :
    Integrable (basis u Y Z k t) P :=
  (integrable_const (1:ℝ)).mono' ((p.basis_obs u k t ht).mono (ℱ.le _) le_rfl).aestronglyMeasurable
    ((p.bound u).mono fun _ h => h t ht k)

theorem Paths.moment_cont (p : Paths P ℱ Y Z) (u : Coord n) (E : Set Ω)
    (k : Index n) (hs : 0 ≤ s) : ContinuousOn (momentOn P Y Z u E k) (Ici s) :=
  continuousOn_of_dominated (μ := P.restrict E) (bound := fun _ => (1:ℝ))
    (F := basis u Y Z k)
    (fun _ ht => (p.integrable u k (hs.trans ht)).restrict.aestronglyMeasurable)
    (fun t ht => ae_restrict_of_ae ((p.bound u).mono fun _ h => h t (hs.trans ht) k))
    (integrable_const _) (ae_restrict_of_ae ((p.cont u).mono fun _ h =>
      (h k).mono (Ici_subset_Ici.mpr hs)))

theorem Tests.deriv (q : Tests P ℱ Y Z u b) (hs : 0 ≤ s)
    (he : MeasurableSet[ℱ s.toNNReal] E) (ht : s < t) (k : Index n) :
    HasDerivAt (momentOn P Y Z u E k) (rhs u b (momentOn P Y Z u E) k t) t := by
  have H := Uniqueness.event_deriv (q.test k) (q.bounded u b k) hs he ht
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :=
    ((q.integrable u (lower k i) (hs.trans ht.le)).restrict (s := E)).mul_const (↑(gain u k i) : ℂ)
  unfold action rhs at H
  rw [integral_sub (integrable_finsetSum _ hi)
    ((q.integrable u k (hs.trans ht.le)).restrict.mul_const _),integral_finsetSum _ hi] at H
  simp only [integral_mul_const] at H
  exact H

theorem Match.propagate (init : Match P Y Z W u E s)
    (q : Tests P ℱ Y Z u b) (p : Tests P ℱ Y W u b) (hs : 0 ≤ s)
    (he : MeasurableSet[ℱ s.toNNReal] E) (ht : s ≤ t) : Match P Y Z W u E t := by
  exact compare_after (fun l => q.moment_cont u E l hs) (fun l => p.moment_cont u E l hs)
    (fun _ hr => q.deriv hs he hr) (fun _ hr => p.deriv hs he hr) init ht

end FlagAreas.Gaussian
