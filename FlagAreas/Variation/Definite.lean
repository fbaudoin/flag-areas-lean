module

public import FlagAreas.Variation.Kernel


/-! Strict positivity of integrated covariance along moving paths. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Variation

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {M : Mesh T} {r : Fin n} [IsProbabilityMeasure P]


open Gaussian Endpoint

def RegularPath (y : ℝ → Coord n) : Prop :=
  (∀ i, ContinuousOn (fun s => y s i) (Ici 0)) ∧
  ∀ s, 0 ≤ s → (∀ i, 0 < y s i) ∧ ∑ i, y s i = 1

def Moving (y : ℝ → Coord n) : Prop :=
  ∀ s t, 0 ≤ s → s < t → ∃ a ∈ Icc s t, ∃ b ∈ Icc s t, y a ≠ y b

def Definite (B : Cov n) : Prop := ∀ u : Coord n, u ≠ 0 → 0 < quadratic B u

variable {Y : ℝ → Ω → Coord n} {ω : Ω}

omit m in
theorem definite (hy : RegularPath (fun s => Y s ω)) (hm : Moving (fun s => Y s ω))
    (hs : 0 ≤ s) (ht : s < t) :
    Definite (covariance 0 Y t ω - covariance 0 Y s ω) := by
  intro u hu
  have H (i j : Fin n) : ContinuousOn (fun a => cov 0 (Y a ω) i j) (Ici 0) := by
    by_cases h : i = j
    · simp only [cov,jointData,h,ite_true]
      exact ((continuousOn_const.sub (hy.1 j)).div (hy.1 j)
        (fun a ha => ((hy.2 a ha).1 j).ne')).add continuousOn_const
    · simp [cov,jointData,h]
      exact continuousOn_const
  let f (i j : Fin n) (a : ℝ) := cov 0 (Y a ω) i j * (u i * u j)
  have hc (i j : Fin n) : ContinuousOn (f i j) (Ici 0) :=
    (H i j).mul continuousOn_const
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      IntervalIntegrable (fun a => ∑ j, f i j a) volume s t := by
    apply ContinuousOn.intervalIntegrable
    exact (continuousOn_finsetSum _ (fun j _ => hc i j)).mono (cut hs ht.le)
  let q (a : ℝ) := quadratic (cov 0 (Y a ω)) u
  have hq : ContinuousOn q (Icc s t) := by
    have H' : ContinuousOn (fun a => ∑ i, ∑ j, f i j a) (Ici 0) := by fun_prop
    exact H'.mono (fun a ha => hs.trans ha.1)
  have e : (∫ a in s..t, q a) = quadratic (covariance 0 Y t ω - covariance 0 Y s ω) u := by
    unfold q quadratic
    rw [intervalIntegral.integral_finsetSum hi]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (f := f i)
      (fun j _ => ((hc i j).mono (cut hs ht.le)).intervalIntegrable)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((H i j).mono (cut le_rfl hs)).intervalIntegrable
      ((H i j).mono (cut hs ht.le)).intervalIntegrable
    simp only [f,covariance,Pi.sub_apply,intervalIntegral.integral_mul_const,← he,
      add_sub_cancel_left]
  have hpos (a : ℝ) (ha : a ∈ Icc s t) : 0 ≤ q a :=
    horizontal_nonneg (hy.2 a (hs.trans ha.1)).1 (hy.2 a (hs.trans ha.1)).2 u
  have hex : ∃ a ∈ Icc s t, 0 < q a := by
    by_contra! h
    obtain ⟨a,ha,b,hb,hne⟩ := hm s t hs ht
    obtain ⟨pa,sa⟩ := hy.2 a (hs.trans ha.1)
    obtain ⟨pb,sb⟩ := hy.2 b (hs.trans hb.1)
    exact hne (null_unique hu pa sa pb sb (le_antisymm (h a ha) (hpos a ha))
      (le_antisymm (h b hb) (hpos b hb)))
  rw [← e]
  simpa only [intervalIntegral.integral_zero] using
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
      (continuousOn_const (c := (0 : ℝ))) hq (fun a ha => hpos a ⟨ha.1.le,ha.2⟩) hex

end FlagAreas.Variation
