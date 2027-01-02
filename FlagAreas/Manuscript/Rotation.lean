module

public import FlagAreas.Manuscript.Density

/-! The common rotation factor of §5, in terms of the reduced §4.3 display. -/

open MeasureTheory FlagAreas.Dirichlet FlagAreas.JacobiProcess

@[expose] public noncomputable section

namespace FlagAreas.Manuscript

variable {n : ℕ} {x y : Coord (n+1)} {b t : ℝ}

/-- Lines 1121–1127. This includes both directions of the change in speed
relative to √2, at every interior endpoint. -/
theorem winding_transform (hn : 0 < n) (hb : 0 < b) (ht : 0 < t)
    (hx : inside x) (hy : inside y) (u : State (n+1)) :
    charFun (windingKernel hn hb ht hx y) u =
      ↑(Real.exp (-t * (∑ i, u i ^ 2) + (2-b^2)*t/2 * (∑ i, u i)^2)) *
        ↑(transform u x y t) := by
  rw [(winding_characteristic hn hb ht hx hy u).1,transform_eq hx hy,
    ← TwoPoint.value_display hn hx hy ht,TwoPoint.value_eq _ _ hx hy,Bridge.phi,
    ← Complex.ofReal_mul]
  congr 1
  have E : -(rate u + Berger.correction b u)*t =
      -t * (∑ i, u i ^ 2) + (2-b^2)*t/2 * (∑ i, u i)^2 + -(rate u)*t := by
    unfold Berger.correction
    ring
  unfold Bridge.ratio Bridge.joint
  rw [E,Real.exp_add]
  ring

/-- Independent sign check for §4.3. Changing signs preserves both
Dirichlet factors. Only the off-diagonal angular covariance contributes. -/
theorem transform_sign {u v : Coord (n+1)} (h : ∀ i, |u i| = |v i|)
    (x y : Coord (n+1)) (t : ℝ) :
    transform u x y t =
      Real.exp (-(t/2) * ((∑ i, u i)^2 - (∑ i, v i)^2)) * transform v x y t := by
  have hs : shapes u = shapes v := by
    funext j
    apply Subtype.ext
    simp [shapes,h]
  have H (a : Coord (n+1)) :
      (∑ j, ∑ k ∈ Finset.univ.erase j, (a j*a k + |a j*a k|)) =
      (∑ i, a i)^2 + (∑ i, |a i|)^2 - 2 * ∑ i, |a i|^2 := by
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _),abs_mul,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← sq,sq_abs]
    ring
  unfold transform
  simp only [H,hs,h]
  simp only [← mul_assoc,← Real.exp_add]
  congr 5
  ring

/-- For the round metric the common rotation cancels the dependence on
the signs. The conclusion holds pointwise in both radial endpoints. -/
theorem round_sign (hn : 0 < n) (ht : 0 < t) (hx : inside x) (hy : inside y)
    (u v : State (n+1)) (h : ∀ i, |u i| = |v i|) :
    let K := windingKernel hn (show (0:ℝ) < 1 by norm_num) ht hx
    charFun (K y) u = charFun (K y) v := by
  have he : (∑ i, u i ^ 2) = ∑ i, v i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sq_abs,h i,sq_abs]
  dsimp only
  rw [winding_transform hn _ ht hx hy,winding_transform hn _ ht hx hy,
    transform_sign (u := u) (v := v) h,Complex.ofReal_mul,← mul_assoc,
    ← Complex.ofReal_mul,← Real.exp_add,he]
  congr 3
  ring

end FlagAreas.Manuscript
