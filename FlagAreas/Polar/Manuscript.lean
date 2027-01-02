module

public import FlagAreas.Polar.Flag
public import FlagAreas.JacobiProcess.Speed

/-! Section 3.3. Antisymmetric Brownian increments on the original flag paths. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Polar

open Driver

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {r : Fin n}
    {T : ℝ} {Y B : Noise n Ω} {X : ℝ → Ω → FullFlag n} {A : ℝ → Ω → State n}

theorem radial_sum (r j : Fin n) (V : Mat n) (d : Fin n → Fin n → ℝ) :
    ∑ i, ∑ l, radial r j i l V * d i l =
      ∑ i, 2 * ‖V r i‖ * ‖V r j‖ * gamma d i j := by
  let f (i l : Fin n) := if i < l then d i l else 0
  have E (i l : Fin n) : radial r j i l V * d i l =
      (if l = j then 2 * ‖V r i‖ * ‖V r j‖ * f i l else 0) +
      (if i = j then -(2 * ‖V r l‖ * ‖V r j‖ * f i l) else 0) := by
    simp [radial,radialNoise,edge,masses,Real.sqrt_sq,f]
    split_ifs <;> subst_vars <;> ring
  simp only [E,Finset.sum_add_distrib,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [gamma,f,h,h.not_gt]
  · simp [gamma,f]
  · simp [gamma,f,h,h.not_gt]

def radialSum (r j : Fin n) (X : ℝ → Ω → FullFlag n) (Y : Noise n Ω)
    (M : Mesh T) (N : ℕ) (x : Ω) : ℝ :=
  ∑ b ∈ Finset.range (M.size N), ∑ i,
    let weightsAt := (X (M.time N b) x).weights r
    2 * Real.sqrt (weightsAt i * weightsAt j) * gamma (deltaAt Y M N b x) i j

variable [IsProbabilityMeasure P]

theorem radial_limit (h : Immersion.System P ℱ r X A U B Y)
    (j : Fin n) (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (radialSum r j X Y M) atTop
      (fun x => (X T x).weights r j - (X 0 x).weights r j -
        ∫ s in (0:ℝ)..T, 2 * (1 - (n:ℝ) * (X s x).weights r j)) := by
  refine (h.polar.radial j T ht M).congr (fun N => ?_) ?_
  · filter_upwards [h.lift] with x hx
    unfold itoSum ito radialSum
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (M.size N))]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e := radial_sum r j (U (M.time N b) x) (deltaAt Y M N b x)
    simp only [← (hx _ (M.nonneg ht N b)).2.1,projection,flag_weights,weights,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),← mul_assoc]
    exact e
  filter_upwards [h.lift] with x hx
  have he (t : ℝ) (ht : 0 ≤ t) : (X t x).weights r j = mass r j (U t x) := by
    rw [← (hx t ht).2.1,projection,flag_weights]
    rfl
  rw [he T ht,he 0 le_rfl]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht'
  rw [uIcc_of_le ht] at ht'
  simp only [drift,he t ht'.1]

/-- The Brownian entries above the diagonal drive the masses. The other
triangle drives the angles. The radial martingale problem uses speed two. -/
theorem prescribed_radial {X : ℝ → Ω → FullFlag (n+1)} {r : Fin (n+1)}
    (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r) :
    JacobiProcess.Radial P ℱ (fun t x => JacobiProcess.massPoint r (X t x))
      (JacobiProcess.shapes 0) ∧
    ∃ Y : Noise (n+1) Ω, Brownian P ℱ Y (off (n+1)) ∧
      ∀ (j : Fin (n+1)) (T : ℝ), 0 ≤ T → ∀ M : Mesh T,
        TendstoInMeasure P (radialSum r j X Y M) atTop
          (fun x => (X T x).weights r j - (X 0 x).weights r j -
            ∫ s in (0:ℝ)..T, 2 * (1 - ((n+1:ℕ):ℝ) * (X s x).weights r j)) := by
  obtain ⟨A,U,B,Y,h,_⟩ := Immersion.realize (by omega) P.toProbabilityMeasure p hi
  exact ⟨JacobiProcess.flag_radial p r,Y,h.polar.brownian,fun j _ ht M => radial_limit h j ht M⟩

end FlagAreas.Polar
