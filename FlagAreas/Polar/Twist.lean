module

public import FlagAreas.Polar.Phase
public import FlagAreas.Rotate.Transfer

/-! Rotating each off-diagonal plane by the difference of the two pivot arguments. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Polar

open Driver Rotate

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {r : Fin n} {φ : Mat n → ℝ} {K : Coefficients n} {δ : ℝ}



variable {F : Family n} {d : Rates n} {Y : Noise n Ω}

def twist (r : Fin n) : Family n := fun l i j V =>
  if pivotProduct r V = 0 then 0 else
    (if l = (i,j) then (phase (V r i) (V r j)).re else 0) -
    (if l = (j,i) then (phase (V r j) (V r i)).im else 0)

theorem twist_regular (r : Fin n) (l : Axes n) : Regular r (twist r l) := by
  constructor
  · intro i j V h
    have H := (pivotProduct_ne r V).mp h
    have hc := (pivotProduct_smooth r).continuous.continuousAt.eventually_ne h
    have k : ContDiffAt ℝ 2 (fun W : Mat n =>
        (if l = (i,j) then (phase (W r i) (W r j)).re else 0) -
        (if l = (j,i) then (phase (W r j) (W r i)).im else 0)) V := by
      apply ContDiffAt.sub
      · by_cases e : l = (i,j)
        · simp only [e,ite_true]
          exact Complex.reCLM.contDiff.contDiffAt.comp V (phase_smooth _ _ _ _ (H i) (H j))
        simp only [ite_eq_right e]
        exact contDiffAt_const
      by_cases e : l = (j,i)
      · simp only [e,ite_true]
        exact Complex.imCLM.contDiff.contDiffAt.comp V (phase_smooth _ _ _ _ (H j) (H i))
      simp only [ite_eq_right e]
      exact contDiffAt_const
    exact k.congr_of_eventuallyEq (hc.mono fun _ hw => by simp [twist,hw])
  · intro V h i j
    simp [twist,h]

theorem twist_apply {V : Frame n} (hv : InChart V r) (u : Vector n) (i j : Fin n) :
    mixture (twist r) u i j V =
      u (i,j) * (phase (V r i) (V r j)).re - u (j,i) * (phase (V r j) (V r i)).im := by
  have H := (pivotProduct_ne r V).mpr hv
  simp [mixture,twist,H,mul_sub,Finset.sum_sub_distrib]

def Symmetric (c : Rates n) := ∀ i j, c (i,j) = c (j,i)

theorem symmetric_full (n : ℕ) : Symmetric (1 : Rates n) := fun _ _ => rfl

theorem symmetric_off (n : ℕ) : Symmetric (off n) := by
  intro i j
  simp [off,eq_comm]

theorem sum_swap (G H : Fin n → Fin n → ℝ)
    (h : ∀ i j, G i j + G j i = H i j + H j i) :
    ∑ i, ∑ j, G i j = ∑ i, ∑ j, H i j := by
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => h i j
  simp only [Finset.sum_add_distrib] at e
  have E (A : Fin n → Fin n → ℝ) : ∑ i, ∑ j, A j i = ∑ i, ∑ j, A i j := Finset.sum_comm
  rw [E G,E H] at e
  linarith

theorem rotation (r : Fin n) (hc : Symmetric c) : Rotation r (twist r) c c := by
  refine ⟨twist_regular _,?_⟩
  intro V hv u
  simp only [Rotate.rate,Rotate.row,Fintype.sum_prod_type,twist_apply hv]
  congr 1
  apply sum_swap
  intro i j
  rw [hc j i,← mul_add,← mul_add,phase_orthogonal (hv i) (hv j)]

end FlagAreas.Polar
