module

public import FlagAreas.Girsanov.Interval
public import FlagAreas.Girsanov.Limit

/-! Conditional characteristic function under the finite-horizon probability of §4.3. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Girsanov

open Driver Rotate Polar

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {r : Fin n} {φ : Mat n → ℝ} {K : Coefficients n} {δ : ℝ}

variable {F : Family n} {d : Rates n} {Y : Noise n Ω}

open Change

variable (r : Fin n) (u : Coord n)

abbrev driver (U : ℝ → Ω → Frame n) (Y : Noise n Ω) :=
  displace (Driver.off n) (shift r u U) Y

abbrev law (P : Measure Ω) (V : Frame n) (U : ℝ → Ω → Frame n) (T : ℝ) :=
  tilted P 0 u (weights V r) (massPath (rowPath U r)) T

theorem characteristic (h : Equations P ℱ r U Y (Driver.off n)) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem horizontalDir P ℱ U)
    {V : Frame n} (hv : InChart V r) (init : ∀ᵐ x ∂P, U 0 x = V)
    (q : Model P ℱ (massPath (rowPath U r)) 0 u (weights V r))
    (hs : 0 ≤ s) (ht : s ≤ t) (hT : t ≤ T) (hA : MeasurableSet[ℱ s.toNNReal] A)
    (v : Rotate.Vector n) :
    (∫ x in A, wave (dot v (Driver.delta (driver r u U Y) s t x)) ∂law r u P V U T) =
      ↑((law r u P V U T).real A) * ↑(Real.exp (-Rotate.rate (Driver.off n) v * (t-s))) := by
  let L := weight r u V U
  have hm := ℱ.le _ _ hA
  have hz : Measurable[ℱ s.toNNReal] (A.indicator (L s)) := by
    have H := q.obs_likelihood s hs
    let _ := ℱ s.toNNReal
    exact H.indicator hA
  have hi (w : ℝ) (hw : 0 ≤ w) := (q.integrable_likelihood hw).indicator hm
  have ha (w : ℝ) (hw : 0 ≤ w) : ∀ᵐ x ∂P, 0 ≤ A.indicator (L w) x := by
    filter_upwards [q.positive] with x hx
    by_cases h : x ∈ A
    · rw [indicator_of_mem h]; exact (hx w hw).le
    simp [h]
  have he : (∫ x, A.indicator (L t) x ∂P) = ∫ x, A.indicator (L s) x ∂P := by
    rw [integral_indicator hm,integral_indicator hm]
    exact q.conserve hs ht hA
  have hs' := hs.trans ht
  have K := mart_interval r u h p hp hs (sub_nonneg.mpr ht) (Mesh.uniform (t-s))
  have H := limit h.brownian (shift_observed r u p) (shift_paths r u h p)
    hs (sub_nonneg.mpr ht) hz (hi s hs) (ha s hs) (hi t hs') (ha t hs') he _ K
  rw [sub_add_cancel] at H
  specialize H (by
    filter_upwards [ratio r u h p hv init q hs ht] with x hx
    by_cases h : x ∈ A
    · rw [indicator_of_mem h,indicator_of_mem h]; exact hx
    simp [h]) v
  have hd := delta_observed h.brownian (shift_observed r u p) hs ht
  have hc : Continuous (fun w => wave (dot v w)) := by unfold wave dot; fun_prop
  have hf : Measurable[ℱ t.toNNReal] (fun x => wave (dot v (Driver.delta (driver r u U Y) s t x))) :=
    hc.measurable.comp hd
  have hA' := ℱ.mono (Real.toNNReal_mono ht) _ hA
  have E : (law r u P V U T).real A = ∫ x, A.indicator (L s) x ∂P := by
    rw [Measure.real,law,q.measure (hs'.trans hT) hm,ENNReal.toReal_ofReal,integral_indicator hm]
    · exact q.conserve hs (ht.trans hT) hA
    exact integral_nonneg_of_ae (ae_restrict_of_ae (q.positive.mono fun _ hx => (hx T (hs'.trans hT)).le))
  rw [E,law,q.average hs' hT hA' hf,← integral_indicator hm,← integral_complex_ofReal,← H]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ A <;> simp [hx,driver]

end FlagAreas.Girsanov
