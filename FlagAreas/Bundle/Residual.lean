module

public import FlagAreas.Bundle.Integral
public import FlagAreas.Area.Unitary

/-! Subtract the connection from the localized winding minus area. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Bundle

variable {n : ℕ} {r : Fin n}
variable {A B D : Mat n} {U : Frame n}

open Complex
open MeasureTheory Driver Area
open scoped NNReal Matrix.Norms.Operator

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Frame n} {Y : Noise n Ω}
    {t : ℝ} {M : Mesh t}
open FlagAreas.Patching
variable {δ : ℝ} (a : ℝ) (r j : Fin n) (hd : 0 < δ)

def residual (p : Mat n × Mat n) : ℝ :=
  error a r j δ hd p + (-(1 - cutoff δ hd (p.1 r j))) * (overlap p.1 p.2 j).im

theorem smooth : ContDiff ℝ 2 (residual a r j hd) := by
  have he := (Matrix.entryLinearMap ℝ ℂ r j).toContinuousLinearMap.contDiff (n := 2)
  have hl : ContDiff ℝ 2 (fun q : Mat n × Mat n => q.1 r j) := he.comp contDiff_fst
  exact (error_smooth a r j hd).add ((contDiff_const.sub
    ((cutoff δ hd).contDiff.comp hl)).neg.mul (imCLM.contDiff.comp (overlap_smooth j)))

theorem horizontal_jet (V : Frame n) (H : Mat n) (hh : Horizontal H) :
    Jet (fun s => residual a r j hd (V,flow V H s)) 0 0
      ((1 - cutoff δ hd (V r j)) * ((1-2*a) * ((entry (V r) j H / V r j)^2).im)) := by
  have K := (error_jet a V H r j hh hd).add
    ((overlap_jet V H j hh).imag.scale (-(1 - cutoff δ hd (V r j))))
  simp only [one_im,zero_im,mul_zero,add_zero] at K
  convert K using 1
  · rfl
  ring

theorem vertical_jet (V : Frame n) (i : Fin n) :
    Jet (fun s => residual a r j hd (V,flow V (Geometry.vertical i) s)) 0 0 0 := by
  let d := (1 - cutoff δ hd (V r j)) * Area.speed i j
  have H : Jet (fun s : ℝ => d * s) 0 d 0 := by
    have HD (t : ℝ) : HasDerivAt (fun s : ℝ => d*s) d t := by
      simpa using! (hasDerivAt_id' t).const_mul d
    refine ⟨mul_zero _, Eventually.of_forall fun t => (HD t).differentiableAt, HD 0, ?_⟩
    rw [show deriv (fun s : ℝ => d * s) = fun _ => d from funext fun t => (HD t).deriv]
    exact hasDerivAt_const _ _
  have HE : Jet (fun s => error a r j δ hd (V,flow V (Geometry.vertical i) s)) 0 d 0 := by
    apply H.congr
    filter_upwards [error_vertical a V r j i hd] with s hs
    rw [hs];unfold d;ring
  have he (A : Mat n) : entry ((1 : Frame n) j) j A = A j j := by
    change ((1 : Mat n) * A) j j = _
    rw [one_mul]
  have K := (entry_flow (1 : Frame n) (Geometry.vertical i) j j).imag
  rw [he,he,vertical_sq] at K
  have e : (Geometry.vertical i j j).im = Area.speed i j := by
    by_cases h : i = j
    · subst i; simp [Geometry.vertical,Area.speed]
    simp [Geometry.vertical,Area.speed,h]
  rw [e] at K
  have G := HE.add (K.scale (-(1 - cutoff δ hd (V r j))))
  simp only [residual,overlap_flow]
  have R : (single i i (1 : ℂ) j j).im = 0 := by by_cases h : i = j <;> simp [h]
  simp [R] at G
  convert G using 1
  · simp
  unfold d
  ring

theorem horizontal_second (V : Frame n) (c : Coeff) (i l : Fin n) :
    deriv (deriv (fun s => weighted (residual a r j hd)
      (param (V,c), flow V (horizontalDir i l) s))) 0 =
      (↑(2 * c.1.val * ((1 - cutoff δ hd (V r j)) * ((1-2*a) * (
        (entry (V r) j (horizontalDir i l) / V r j)^2).im))) : ℂ) := by
  have H := horizontal_jet a r j hd V _ (horizontalDir_horizontal i l)
  have H' := ((H.scale (2*c.1.val)).add (H.sq_zero.scale c.2.val)).toComplex.acceleration.deriv
  simp only [mul_zero,add_zero] at H'
  exact H'

theorem axis_second (V : Frame n) (c : Coeff) (i : Fin n) :
    deriv (deriv (fun s => weighted (residual a r j hd)
      (param (V,c), flow V (Geometry.vertical i) s))) 0 = 0 := by
  have H := vertical_jet a r j hd V i
  have H' := ((H.scale (2*c.1.val)).add (H.sq_zero.scale c.2.val)).toComplex.acceleration.deriv
  simp only [mul_zero,add_zero,ofReal_zero] at H'
  exact H'

theorem drift (V : Frame n) (c : Coeff) :
    matrixDrift direction (residual a r j hd) (V,c) V = 0 := by
  rw [matrixDrift,operator_split]
  have H := horizontal_mul (V r) (V r) j j
  simp only [ite_true,horizontalNoise,← sq] at H
  simp only [matrixOperator,horizontal_second,axis_second,← Complex.ofReal_sum,
    ← Finset.mul_sum,← Complex.im_sum,div_pow,← Finset.sum_div,H,zero_div,
    zero_im,mul_zero,ofReal_zero,Finset.sum_const_zero,add_zero]

theorem vanish [IsProbabilityMeasure P] (p : ContinuousFrame P ℱ X)
    (hp : MatrixProblem direction P ℱ X) (ht : 0 ≤ t) (M : Mesh t) :
    TendstoInMeasure P (meshSum (view (residual a r j hd)) X M) atTop (fun _ => 0) := by
  have h := matrix_flat (smooth a r j hd) (fun V => by
    simp [residual,error_self]) (drift a r j hd) p hp
  have hc : CompactSpace (Frame n) := inferInstance
  exact @Flat.vanish (Frame n) Ω _ hc _ P _ ℱ X t _ _ h M ht

end FlagAreas.Bundle
