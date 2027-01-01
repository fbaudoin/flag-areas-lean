module

public import FlagAreas.Girsanov.Tilt

/-! Pairwise cancellation gives the shifted Jacobi drift. -/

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

variable (k : Fin n)

def correction (V : Frame n) :=
  ∑ i, ∑ j, radial r k i j V * ((Driver.off n (i,j):ℝ) * theta r u i j V)

def jacobi (V : Frame n) :=
  2 * (1 + |u k| - ((n:ℝ) + ∑ j, |u j|) * mass r k V)

theorem drift_eq (V : Frame n) (hv : InChart V r) :
    Polar.drift r k V + correction r u k V = jacobi r u k V := by
  let g (i j : Fin n) :=
    if j = k then 2 * (weights V r i * |u j| - weights V r j * |u i|) else 0
  have H (i j : Fin n) :
      radial r k i j V * ((Driver.off n (i,j):ℝ) * theta r u i j V) =
        if i < j then g i j + g j i else 0 := by
    by_cases h : i < j
    · have hi := norm_ne_zero_iff.mpr (hv i)
      have hj := norm_ne_zero_iff.mpr (hv j)
      simp [radial,h,theta,Driver.off,h.ne,g,radialNoise,edge,masses,weights,
        Real.sqrt_sq (norm_nonneg _)]
      split_ifs <;> field_simp <;> ring
    simp [theta,h]
  have E : correction r u k V = pairs (fun i j => g i j + g j i) := by
    simp only [correction,H,pairs]
  rw [E,pairs_swap,Finset.sum_eq_single k]
  · have F : ∑ i ∈ Finset.univ.erase k, g i k = ∑ i, g i k := by
      have h := Finset.sum_erase_add _ (fun i => g i k) (Finset.mem_univ k)
      rw [show g k k = 0 by simp [g],add_zero] at h
      exact h
    rw [F]
    simp only [g,ite_true,← Finset.mul_sum,Finset.sum_sub_distrib,
      ← Finset.sum_mul,weights_sum,Polar.drift,jacobi,mass]
    unfold weights
    ring
  · intro j _ hj
    simp [g,hj]
  simp

end FlagAreas.Girsanov
