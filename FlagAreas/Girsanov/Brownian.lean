module

public import FlagAreas.Girsanov.Characteristic

/-! Girsanov's Brownian motion on the original filtration up to the chosen horizon. -/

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

structure BrownianOn (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (B : Noise n Ω)
    (c : Rates n) (T : ℝ) : Prop where
  adapted : ∀ i j t, 0 ≤ t → Measurable[ℱ t.toNNReal] (B i j t)
  paths : ∀ᵐ x ∂P, ∀ i j, B i j 0 x = 0 ∧ ContinuousOn (fun t => B i j t x) (Ici 0)
  law : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T → ∀ ⦃A⦄, MeasurableSet[ℱ s.toNNReal] A →
    (P.restrict A).map (Driver.delta B s t) = P A • gaussian c (t-s).toNNReal

theorem brownian (h : Equations P ℱ r U Y (Driver.off n)) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem horizontalDir P ℱ U)
    {V : Frame n} (hv : InChart V r) (init : ∀ᵐ x ∂P, U 0 x = V)
    (q : Model P ℱ (massPath (rowPath U r)) 0 u (weights V r)) (hT : 0 ≤ T) :
    BrownianOn (law r u P V U T) ℱ (driver r u U Y) (Driver.off n) T := by
  let Q := law r u P V U T
  have : IsProbabilityMeasure Q := q.probability hT
  have ho := shift_observed r u p
  refine ⟨fun i j t ht => adapted h.brownian ho i j ht,
    (q.equivalent hT).1.ae_le (paths h.brownian (shift_paths r u h p)),?_⟩
  intro s t hs ht htT A hA
  have hm := (delta_observed h.brownian ho hs ht).mono (ℱ.le _) le_rfl
  change (Q.restrict A).map (Driver.delta (displace (Driver.off n) (shift r u U) Y) s t) =
    Q A • gaussian (Driver.off n) (t-s).toNNReal
  have : IsFiniteMeasure (Q A • gaussian (Driver.off n) (t-s).toNNReal) := ⟨by simp⟩
  apply (MeasurableEquiv.toLp 2 (Axes n → ℝ)).map_measurableEquiv_injective
  apply Measure.ext_of_charFun
  funext v
  rw [MeasurableEquiv.coe_toLp,Measure.map_map (WithLp.measurable_toLp _ _) hm,
    Measure.map_smul _ (WithLp.measurable_toLp _ _).aemeasurable,charFun_apply,charFun_apply,
    integral_map ((WithLp.measurable_toLp _ _).comp hm).aemeasurable (by fun_prop),
    integral_smul_measure,integral_map (WithLp.measurable_toLp _ _).aemeasurable (by fun_prop),
    Complex.real_smul]
  have H := characteristic r u h p hp hv init q hs ht htT hA v.ofLp
  have E := gaussian_dot (Driver.off n) (t-s).toNNReal v.ofLp
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr ht)] at E
  rw [← E] at H
  simpa [dot,wave,PiLp.inner_apply,Measure.real,Q,driver] using H

end FlagAreas.Girsanov
