module

public import FlagAreas.Speeds.Prescribed
public import FlagAreas.Joint.Masses

/-! The joint generator of masses and angles when each angle has its own speed. -/

open Filter Topology MeasureTheory Set Matrix Complex
open FlagAreas.Geometry FlagAreas.Patching FlagAreas.Gaussian
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Speeds

variable {n : ℕ}

/-- Half the squared speeds, as coefficients of the angular second derivatives. -/
def torusCov (c : Coord n) : Cov n := fun j k => if j = k then (c j)^2 / 2 else 0

theorem speed_entry (c : Coord n) (v : Row n) (r i : Fin n) :
    entry v r (speedDir c i i) = if i = r then v i * (↑(c i) * I) else 0 := by
  simp [entry,speedDir,Matrix.single_apply,ite_and]

theorem speed_products (c : Coord n) (v w : Row n) (j k : Fin n) (g : ℂ → ℂ) (hg : g 0 = 0) :
    (∑ a, ∑ l, entry v j (speedDir c a l) * g (entry w k (speedDir c a l))) =
      (∑ a, ∑ l, horizontalNoise v j a l * g (horizontalNoise w k a l)) +
        if j = k then v j * (↑(c j) * I) * g (w j * (↑(c j) * I)) else 0 := by
  have he (a l : Fin n) :
      entry v j (speedDir c a l) * g (entry w k (speedDir c a l)) =
        horizontalNoise v j a l * g (horizontalNoise w k a l) +
          if a = l then (if a = j then
            (if j = k then v j * (↑(c j) * I) * g (w j * (↑(c j) * I)) else 0) else 0) else 0 := by
    by_cases h : a = l
    · subst l
      rw [speed_entry,speed_entry]
      by_cases hj : a = j
      · subst j
        by_cases hk : a = k <;> simp [hk,horizontalNoise,horizontalDir,hg]
      · simp [hj,horizontalNoise,horizontalDir]
    · simp [speedDir,h,horizontalNoise,horizontalDir]
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,
    Finset.sum_ite_eq']

theorem speed_sq (c : Coord n) (i j : Fin n) :
    (speedDir c i j)^2 = (horizontalDir i j)^2 +
      if i = j then (-(c i:ℂ)^2) • single i i 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [speedDir,horizontalDir,↓reduceIte,sq,zero_mul,zero_add,single_mul_single_same]
    rw [← sq,mul_pow,I_sq]
    simp [Matrix.single_neg,sq]
  · simp [speedDir,horizontalDir,h]

theorem speed_data (c : Coord n) (U : Frame n) (r : Fin n) :
    matrixData (speedDir c) (U r) = rowModel (torusCov c) (U r) := by
  unfold matrixData rowModel
  congr 1
  · funext j
    have e : (∑ i : Fin n, ∑ l, (speedDir c i l)^2) =
        -(2 * ((n:ℂ)-1)) • (1 : Mat n) + ∑ i, (-(c i:ℂ)^2) • single i i 1 := by
      simp only [speed_sq,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,
        sum_horizontal_sq]
    have h : entry (U r) j (∑ i, (-(c i:ℂ)^2) • single i i 1) = -(c j:ℂ)^2 * U r j := by
      simp only [map_sum,map_smul,entry_single,smul_eq_mul,mul_ite,mul_zero,
        Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    rw [e,map_add,h,map_smul,entry_one,smul_eq_mul]
    simp [torusCov]
    ring
  · funext j k
    have H := speed_products c (U r) (U r) j k id rfl
    simp only [id_eq,horizontal_mul] at H
    rw [H]
    by_cases h : j = k
    · subst k
      simp [torusCov,delta]
      ring_nf
      simp [I_sq]
    · simp [torusCov,delta,h]
  · funext j k
    rw [speed_products c _ _ j k _ (map_zero _),horizontal_mul_conj,row_norm]
    by_cases h : j = k
    · subst k
      simp [torusCov,delta]
      ring_nf
      simp [I_sq]
    · simp [torusCov,delta,h]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {r : Fin n} {D : Directions n} {B : Cov n}

theorem positive_phase (p : ContinuousFrame P ℱ U)
    (H : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → InChart (U t x) r)
    (hi : ∀ᵐ x ∂P, Immersion.Positive r (U 0 x)) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → ∀ j,
      (‖U t x r j‖ : ℂ) * cexp (↑(wind (rowPath U r) t x j) * I) = U t x r j := by
  filter_upwards [H,hi,p.paths] with x hx h0 hc t ht j
  have e := increment_phase (z := fun s => U s x r j)
    ((continuous_subtypeVal.matrix_elem r j).comp_continuousOn hc) (fun s hs => hx s hs j) ht
  rw [h0.2 j,zero_add] at e
  simpa only [rowPath,wind,max_eq_left ht,WithLp.ofLp_toLp] using e

/-- A positive initial pivot row fixes the initial angles at zero. -/
theorem positive_model (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hd : ∀ V : Frame n, matrixData D (V r) = rowModel B (V r))
    (H : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → InChart (U t x) r)
    (hi : ∀ᵐ x ∂P, Immersion.Positive r (U 0 x)) : ChartModel P ℱ U r B 0 := by
  have q := p.lift H
  have c := q.closed r
  have E : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → rowExp (logState 0 (rowPath U r) t x) = U t x r := by
    filter_upwards [H,positive_phase p H hi] with x hx he t ht
    funext j
    have e := he t ht j
    simpa only [rowExp,logState,Pi.zero_apply,zero_add,Complex.exp_add,← Complex.ofReal_exp,
      rowPath,Real.exp_log (norm_pos_iff.mpr (hx t ht j))] using e
  refine ⟨p,⟨c.radial,c.angle,?_⟩,H,fun V => ⟨D,hd V⟩,?_,fun hf L => hp.chart hd p 0 E hf L⟩
  · filter_upwards [H,c.paths] with x hx hc
    exact ⟨hc.1,hc.2.1,fun t ht j => ⟨weight_pos _ _ (hx t ht) j,(hc.2.2 t ht j).2⟩⟩
  filter_upwards [H,q.paths] with x hx hq
  apply continuousOn_pi.mpr
  intro j
  have hc := (((continuous_subtypeVal.matrix_elem r j).comp_continuousOn hq.1).norm).log
    (fun t ht => norm_ne_zero_iff.mpr (hx t ht j))
  have hw := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp_continuousOn hq.2
  exact hc.ofReal.add ((continuousOn_const.add hw).ofReal.mul continuousOn_const)

theorem angular_continuous {f : Test n} {z : Coord n × Coord n} (B : Cov n)
    (h : ContDiffAt ℝ 2 (Function.uncurry f) z) (hz : ∀ j, 0 < z.1 j) :
    ContinuousAt (Function.uncurry (angularGenerator B f)) z := by
  have h₁ (j : Fin n) := first_smooth (k := 1) h j
  have aa (j i : Fin n) := (first_smooth (k := 0) (h₁ j).2 i).2.continuousAt
  have H : ContinuousAt (fun y : Coord n × Coord n =>
      ∑ j, ∑ k, (B j k : ℂ) * da (da f j) k y.1 y.2) z :=
    tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ =>
      continuousAt_const.mul (aa j i)
  exact (joint_continuous h hz).add H

variable [IsProbabilityMeasure P] {a : Coord n}

/-- Every C² test on the positive orthant, centered at its initial value. -/
theorem angular_increments (p : ChartModel P ℱ U r B a) (f : Coord n → Coord n → ℂ)
    (hf : ∀ z ∈ orthant n, ContDiffAt ℝ 2 (Function.uncurry f) z) :
    LocalTest P ℱ
      (increment (fun t ω => f (weights (U t ω) r) (wind (rowPath U r) t ω)))
      (fun t ω => angularGenerator B f (weights (U t ω) r) (wind (rowPath U r) t ω)) := by
  obtain ⟨F,hF,eF⟩ := p.read (f := Function.uncurry f)
    (fun z hz => (hf z hz).continuousAt.continuousWithinAt)
  obtain ⟨G,hG,eG⟩ := p.read (f := Function.uncurry (angularGenerator B f))
    (fun z hz => (angular_continuous B (hf z hz) hz).continuousWithinAt)
  have L (l : Row n) : LocalChart P ℱ (logState a (rowPath U r)) F G l := by
    apply local_congr (p.chart hf l).localChart
    filter_upwards [eF,eG] with x hx hy t ht
    exact ⟨hx.2 t ht,hy.2 t ht⟩
  apply (increment_test (p.cont.observed r a) L p.paths hF hG
    (eF.mono fun _ h => h.1) (eG.mono fun _ h => h.1)).congr
  filter_upwards [eF,eG] with x hx hy t ht
  exact ⟨congrArg₂ (· - ·) (hx.2 t ht) (hx.2 0 le_rfl),hy.2 t ht⟩

end FlagAreas.Speeds
