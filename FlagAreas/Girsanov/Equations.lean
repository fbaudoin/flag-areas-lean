module

public import FlagAreas.Girsanov.Drift
public import FlagAreas.Girsanov.Variation
public import FlagAreas.Girsanov.Brownian

/-! Polar equations after Girsanov transformation on a finite horizon. -/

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

variable (k : Fin n) {Q : Measure Ω} [IsFiniteMeasure Q]

omit [IsProbabilityMeasure P] in
theorem coefficients (p : ContinuousFrame P ℱ U) (i j : Fin n) (t : ℝ) (ht : 0 ≤ t) :
    Measurable (fun x => radial r k i j (U t x)) ∧
    Measurable (fun x => angular r k i j (U t x)) := by
  have H (l : Fin n) : Measurable (fun x => U t x r l) :=
    (p.entry ⟨t,ht⟩ r l).mono (ℱ.le _) le_rfl
  simp only [radial_eq,angular_eq]
  split_ifs <;> constructor <;> fun_prop

omit [IsProbabilityMeasure P] in
theorem continuous_coeff (p : ContinuousFrame P ℱ U) (hi : Inside P U r)
    (hk : ∀ i j, Smooth r (K i j)) :
    ∀ᵐ x ∂P, ∀ i j, ContinuousOn (fun v => K i j (U v x)) (Ici 0) := by
  filter_upwards [p.paths,hi] with x hc hx i j t ht
  exact ((hk i j _ ((pivotProduct_ne r _).mpr (hx t ht))).continuousAt
    ).comp_continuousWithinAt (f := fun s => (U s x : Mat n)) ((continuous_subtypeVal.comp_continuousOn hc) t ht)

theorem angular_zero (V : Frame n) (i j : Fin n) :
    angular r k i j V * ((Driver.off n (i,j):ℝ) * theta r u i j V) = 0 := by
  by_cases h : i < j
  · simp [angular,h.ne,not_lt.mpr h.le]
  simp [theta,h]

omit [IsProbabilityMeasure P] in
theorem unchanged (hq : Q ≪ P) (h : Equations P ℱ r U Y (Driver.off n))
    (p : ContinuousFrame P ℱ U) :
    AngularEquation Q r U (driver r u U Y) := by
  intro l t ht M
  have H := transport hq h.brownian (shift_observed r u p) (shift_paths r u h p)
    (fun i j t ht => (coefficients r l p i j t ht).2)
    (continuous_coeff r p h.inside (angular_smooth r l)) ht M (h.angular l t ht M)
  simpa only [expense,shift,Rotate.row,angular_zero,Finset.sum_const_zero,
    intervalIntegral.integral_zero,sub_zero] using H

omit [IsProbabilityMeasure P] in
theorem shifted (hq : Q ≪ P) (h : Equations P ℱ r U Y (Driver.off n))
    (p : ContinuousFrame P ℱ U) :
    Equation Q U (driver r u U Y) (mass r k) (radial r k) (jacobi r u k) := by
  intro t ht M
  have H := transport hq h.brownian (shift_observed r u p) (shift_paths r u h p)
    (fun i j t ht => (coefficients r k p i j t ht).1)
    (continuous_coeff r p h.inside (radial_smooth r k)) ht M (h.radial k t ht M)
  apply H.congr_right
  apply hq.ae_le
  filter_upwards [p.paths,h.inside] with x hc hx
  have hd := (drift_cont r k).comp_continuousOn hc
  have hj : Continuous (jacobi r u k) := continuous_const.mul (continuous_const.sub
    (continuous_const.mul ((mass_smooth r k).continuous.comp continuous_subtypeVal)))
  have hi := integrable_on (hj.comp_continuousOn hc) le_rfl ht
  have he : (∫ v in (0:ℝ)..t, correction r u k (U v x)) =
      timeIntegral (jacobi r u k) U t x - timeIntegral (Polar.drift r k) U t x := by
    unfold timeIntegral
    rw [← intervalIntegral.integral_sub (f := fun v => jacobi r u k (U v x)) (g := fun v => Polar.drift r k (U v x)) hi (integrable_on hd le_rfl ht)]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le ht] at hv
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (drift_eq r u k _ (hx v hv.1)))
  change _ - (∫ v in (0:ℝ)..t, correction r u k (U v x)) = _
  rw [he]
  ring

/-- The Brownian law is asserted through the horizon. Both mesh limits
persist beyond it by absolute continuity, without a Brownian claim there. -/
structure System (Q : Measure Ω) (ℱ : Filtration ℝ≥0 m) (U : ℝ → Ω → Frame n)
    (Y : Noise n Ω) (T : ℝ) : Prop where
  probability : IsProbabilityMeasure Q
  brownian : BrownianOn Q ℱ Y (Driver.off n) T
  inside : Inside Q U r
  radial : ∀ l, Equation Q U Y (mass r l) (radial r l) (jacobi r u l)
  angular : AngularEquation Q r U Y

theorem system (h : Equations P ℱ r U Y (Driver.off n)) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem horizontalDir P ℱ U)
    {V : Frame n} (hv : InChart V r) (init : ∀ᵐ x ∂P, U 0 x = V)
    (q : Model P ℱ (massPath (rowPath U r)) 0 u (weights V r)) (hT : 0 ≤ T) :
    System r u (law r u P V U T) ℱ U (driver r u U Y) T := by
  have := q.probability hT
  have ha := (q.equivalent hT).1
  exact ⟨this,brownian r u h p hp hv init q hT,ha.ae_le h.inside,
    fun l => shifted r u l ha h p,unchanged r u ha h p⟩

end FlagAreas.Girsanov
