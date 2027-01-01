module

public import FlagAreas.Polar.Angular

/-! Local Itô formula with constant drift, for the log radii in §4.3. -/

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

variable {w : Frame n → Fin n → Fin n → ℝ}

theorem constant_drift (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hD : ∀ i j, Skew (D i j)) (hi : Inside P U r)
    (hφ : Smooth r φ) (hK : ∀ i j, Smooth r (K i j))
    (h : ∀ (V : Frame n), InChart V r → ∀ i j, Jet (fun s => change φ (V,flow V (D i j) s))
      0 (velocity K V (D i j)) (w V i j))
    (hw : ∀ V, InChart V r → (∑ i, ∑ j, w V i j) / 2 = a)
    (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (meshSum (view (Driver.firstOrder K)) U M) atTop
      (fun x => φ (U T x) - φ (U 0 x) - a*T) := by
  let G (k : ℕ) (V : Frame n) := mask r (scale_pos k) V * a
  let R (k : ℕ) := remainderTerm (cutChange r (scale_pos k) φ) (cutField r (scale_pos k) K)
  let Z (k N : ℕ) (x : Ω) := meshSum (view (R k)) U M N x -
    left (fun t => G k (shifted U 0 x t)) M N
  have hz (k : ℕ) : TendstoInMeasure P (Z k) atTop (fun _ => 0) := by
    have hd := scale_pos k
    have H := hφ.truncate (half_pos hd)
    have hc : ContDiff ℝ 2 (cutChange r hd φ) := ((mask_smooth r hd).comp contDiff_fst).mul
      ((H.comp contDiff_snd).sub (H.comp contDiff_fst))
    have hg : Continuous (G k) :=
      ((mask_smooth r hd).continuous.comp continuous_subtypeVal).mul continuous_const
    have hr : Centered D (R k) (G k) := by
      apply remainderTerm_centered hD (w := fun V i j => mask r hd V * w V i j)
      · intro V i j
        rw [cut_velocity]
        exact cut_jet hd (fun hv => h V hv i j)
      intro V
      simp only [← Finset.mul_sum,mul_div_assoc,G]
      by_cases hv : mask r hd V = 0
      · simp [hv]
      have hv' : InChart V r := (pivotProduct_ne r V).mp
        (norm_pos_iff.mp ((half_pos hd).trans (mask_large hd hv)))
      rw [hw V hv']
    have L := hr.converges p hp (remainderTerm_smooth hc
      (K := cutField r hd K) (fun i j => (hK i j).truncate hd))
      (remainderTerm_diag (fun V => by simp [cutChange,Driver.weighted,change])) hg ht M
    exact (Driver.sub L (drift_limit p hg ht M)).congr_right (.of_forall fun _ => sub_self _)
  have L := local_zero p hi ht M (Y := fun N x =>
    φ (U T x) - φ (U 0 x) - a*T - meshSum (view (Driver.firstOrder K)) U M N x) hz (by
      intro k
      filter_upwards [M.finish] with N hN x hx
      have hd := scale_pos k
      have hk : left (fun t => G k (shifted U 0 x t)) M N = a*T := by
        trans ∑ j ∈ Finset.range (M.size N), a * (M.time N (j+1) - M.time N j)
        · refine Finset.sum_congr rfl fun j hj => ?_
          simp [G,shift_eval le_rfl (M.nonneg ht N j),
            mask_one hd (hx N j (Finset.mem_range.mp hj).le)]
        rw [← Finset.mul_sum,Finset.sum_range_sub (M.time N),M.start,hN,sub_zero]
      unfold Z
      rw [hk,sub_right_comm (φ _ - φ _) (a*T)]
      congr 1
      trans ∑ j ∈ Finset.range (M.size N),
        (φ (U (M.time N (j+1)) x) - φ (U (M.time N j) x) -
          increments (view (Driver.firstOrder K)) U M N x j)
      · apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have h1 := hx N j hj'.le
        have h2 := hx N (j+1) hj'
        simp [increments,view,R,remainderTerm,Driver.firstOrder,cutField,cutChange,
          Driver.weighted,change,truncate,mask_one hd h1,
          mask_one (half_pos hd) ((half_lt_self hd).le.trans h1),
          mask_one (half_pos hd) ((half_lt_self hd).le.trans h2)]
      rw [Finset.sum_sub_distrib,Finset.sum_range_sub (fun j => φ (U (M.time N j) x)),M.start,hN]
      rfl)
  rw [tendstoInMeasure_iff_measureReal_norm] at L ⊢
  simp only [sub_zero] at L
  simpa only [norm_sub_rev (φ _ - φ _ - _) _] using L

end FlagAreas.Girsanov
