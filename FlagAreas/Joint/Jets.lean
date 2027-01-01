module

public import FlagAreas.Joint.Mixed

/-! First and second velocities in the lifted chart. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Joint

variable {n : ℕ}


variable (U : Frame n) (r : Fin n)

def accel (H : Mat n) : Coord n := fun j =>
  (entry (U r) j (H^2) / U r j - (entry (U r) j H / U r j)^2).im

theorem angle_jet (hu : InChart U r) (a : Coord n) (H : Mat n) :
    Jet (movingPhase U r a H) a (angleSpeed U r H) (accel U r H) := by
  have K (j : Fin n) := (entry_flow U H r j).phase (a j) (hu j)
  have he := eventually_all.mpr fun j => (K j).regular
  refine ⟨funext fun j => (K j).value,he.mono (fun _ hs => differentiableAt_pi.mpr hs),
    hasDerivAt_pi.mpr fun j => (K j).velocity,?_⟩
  have hd : HasDerivAt (fun s j => deriv (fun v => movingPhase U r a H v j) s)
      (accel U r H) 0 := hasDerivAt_pi.mpr fun j => (K j).acceleration
  exact hd.congr_of_eventuallyEq (he.mono fun _ hs => deriv_pi hs)

def chartSecond (i l : Fin n) := if i = l then 0 else chartAccel U r i l

theorem affine_jet (hu : InChart U r) (i l : Fin n) :
    Jet (fun s => ratios r (flow U (horizontalDir i l) s)) (ratios r U)
      (chartSpeed U r i l) (chartSecond U r i l) := by
  by_cases h : i = l
  · subst l
    rw [diagonal_zero U r hu]
    simp only [horizontalDir,ite_true,chartSecond,flow,smul_zero,NormedSpace.exp_zero,mul_one]
    exact ⟨rfl,Eventually.of_forall fun _ => differentiableAt_const _,hasDerivAt_const _ _,
      by simp; exact hasDerivAt_const _ _⟩
  · simpa [horizontalDir,chartSecond,h] using chart_jet U r hu i l

theorem angle_drift :
    ∑ i, ∑ l, accel U r (horizontalDir i l) = 0 := by
  have H := congrArg (fun c : RowData n => (c.polar (U r)).angle) (horizontal_data U r)
  simp only [matrixData_sum,sumRows_polar,sumData,singleRow_polar,curveData,model_angle,
    ← Finset.sum_div] at H
  funext j
  have E := congrFun H j
  simp only [Finset.sum_apply,Pi.zero_apply]
  exact (div_eq_zero_iff.mp E).resolve_right (by norm_num)

def angleCov (r : Fin n) (z : AffineSpace n) (j k : Fin n) : ℝ :=
  if j = k then radius r z j else 1

theorem angle_cov (hu : InChart U r) (j k : Fin n) :
    ∑ i, ∑ l, angleSpeed U r (horizontalDir i l) j * angleSpeed U r (horizontalDir i l) k =
      angleCov r (ratios r U) j k := by
  have H := congrArg (fun c : RowData n => (c.polar (U r)).aa j k) (horizontal_data U r)
  simp only [matrixData_sum,sumRows_polar,sumData,singleRow_polar,curveData,
    model_aa _ _ (weight_pos U r hu)] at H
  refine H.trans ?_
  change (jointData (weights U r)).aa j k + 2 * (0 : ℝ) = _
  by_cases e : j = k
  · subst k
    simp only [angleCov,jointData,ite_true,mul_zero,add_zero,weight_radius U r hu]
    change (1 - 1 / (1 + radiusSq U r j)) / (1 / (1 + radiusSq U r j)) = radiusSq U r j
    have h : 0 ≤ radiusSq U r j := Finset.sum_nonneg fun _ _ => sq_nonneg _
    field_simp
    ring
  · simp [angleCov,jointData,e]

abbrev Space (n : ℕ) := AffineSpace n × Coord n
abbrev Hessian (n : ℕ) := Space n →L[ℝ] Space n →L[ℝ] ℂ

theorem pair_jet {f : ℝ → AffineSpace n} {g : ℝ → Coord n}
    {x v w : AffineSpace n} {a b c : Coord n}
    (hf : Jet f x v w) (hg : Jet g a b c) :
    Jet (fun t => (f t,g t)) (x,a) (v,b) (w,c) := by
  refine ⟨Prod.ext hf.value hg.value,?_,hf.velocity.prodMk hg.velocity,?_⟩
  · exact (hf.regular.and hg.regular).mono fun _ h => h.1.prodMk h.2
  · apply (hf.acceleration.prodMk hg.acceleration).congr_of_eventuallyEq
    exact (hf.regular.and hg.regular).mono fun _ h =>
      (h.1.hasDerivAt.prodMk h.2.hasDerivAt).deriv

theorem split_second {f : ℝ → AffineSpace n} {g : ℝ → Coord n}
    {x v w : AffineSpace n} {a b c : Coord n} {F : Space n → ℂ}
    (hf : Jet f x v w) (hg : Jet g a b c) (h : ContDiffAt ℝ 2 F (x,a)) :
    let H := fderiv ℝ (fderiv ℝ F) (x,a)
    deriv (deriv (fun t => F (f t,g t))) 0 =
      deriv (deriv (fun t => F (f t,a))) 0 + H (0,b) (0,b) +
        fderiv ℝ F (x,a) (0,c) + 2 * H (v,0) (0,b) := by
  have K : Jet (fun _ => a) a 0 0 :=
    ⟨rfl,Eventually.of_forall fun _ => differentiableAt_const _,hasDerivAt_const _ _,
      by simp; exact hasDerivAt_const _ _⟩
  have sy := h.isSymmSndFDerivAt (by simp) (0,b) (v,0)
  dsimp only
  rw [(pair_jet hf hg).compose_second h,(pair_jet hf K).compose_second h]
  rw [show (v,b) = (v,0) + (0,b) by simp,show (w,c) = (w,0) + (0,c) by simp]
  have ea (L M : Space n →L[ℝ] ℂ) (z : Space n) : (L+M) z = L z + M z := rfl
  simp only [map_add,ea,sy]
  ring

end FlagAreas.Joint
