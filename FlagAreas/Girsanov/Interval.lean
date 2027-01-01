module

public import FlagAreas.Girsanov.Displace

/-! Log-likelihood increments on arbitrary deterministic subintervals. -/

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

theorem mart_interval (h : Equations P ℱ r U Y (Driver.off n)) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem horizontalDir P ℱ U) (hs : 0 ≤ s) (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (fun N => Rotate.running (shift r u U) Y s M N (M.size N))
      atTop (fun x => martPart r u U (T+s) x - martPart r u U s x) := by
  have H (t : ℝ) (ht : 0 ≤ t) (L : Mesh t) :
      TendstoInMeasure P (fun N => Rotate.running (shift r u U) Y 0 L N (L.size N))
        atTop (martPart r u U t) := by
    apply (mart_limit r u h p hp ht L).congr_left
    intro N
    exact .of_forall fun x => (running_eq (theta r u) U Y L N x).symm
  have hN : Tendsto (fun N : ℕ => N+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  apply (Driver.sub (H _ (add_nonneg ht hs) (prepend hs ht M))
    ((H _ hs (Mesh.uniform s)).comp hN)).congr_left
  intro N
  filter_upwards with x
  simp only [Function.comp_apply,running_split]
  exact add_sub_cancel_left _ _

abbrev weight (V : Frame n) (U : ℝ → Ω → Frame n) :=
  likelihood 0 u (weights V r) (massPath (rowPath U r))

omit [IsProbabilityMeasure P] in
theorem ratio (h : Equations P ℱ r U Y (Driver.off n)) (p : ContinuousFrame P ℱ U)
    {V : Frame n} (hv : InChart V r) (init : ∀ᵐ x ∂P, U 0 x = V)
    (q : Model P ℱ (massPath (rowPath U r)) 0 u (weights V r))
    (hs : 0 ≤ s) (ht : s ≤ t) :
    ∀ᵐ x ∂P, weight r u V U t x = weight r u V U s x *
      Real.exp (martPart r u U t x - martPart r u U s x -
        ∫ v in s..t, Rotate.rate (Driver.off n) (shift r u U v x)) := by
  filter_upwards [likelihood_exp r u h p hv init q,shift_paths r u h p] with x hx hc
  unfold weight
  rw [hx t (hs.trans ht),hx s hs,← Real.exp_add,split_integral hc (rate_cont _) hs ht]
  unfold compensator
  congr 1
  ring

end FlagAreas.Girsanov
