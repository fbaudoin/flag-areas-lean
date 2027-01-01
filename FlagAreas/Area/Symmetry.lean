module

public import FlagAreas.Area.Existence

/-! The symmetric and left sums have the same limits for the projection
of a full unitary frame. The vertical changes of argument cancel exactly. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Area

variable {n : ℕ} (a : ℝ) (r j : Fin n) {δ : ℝ} (hd : 0 < δ)

def adjust (p : Mat n × Mat n) := error a r j δ hd p + -1 * error 0 r j δ hd p

theorem adjust_second (V : Frame n) (c : Coeff) (i l : Fin n) :
    deriv (deriv (fun s => weighted (adjust a r j hd)
      (param (V,c), flow V (horizontalDir i l) s))) 0 =
      Complex.ofReal (2 * c.1.val * ((1 - cutoff δ hd (V r j)) * ((-2*a) *
        ((entry (V r) j (horizontalDir i l) / V r j)^2).im))) := by
  have H := (error_jet a V _ r j (horizontalDir_horizontal i l) hd).add
    ((error_jet 0 V _ r j (horizontalDir_horizontal i l) hd).scale (-1))
  simp only [mul_zero, add_zero] at H
  have H' := ((H.scale (2*c.1.val)).add (H.sq_zero.scale c.2.val)).toComplex.acceleration.deriv
  simp only [mul_zero, add_zero] at H'
  refine H'.trans ?_
  congr 1
  ring

theorem adjust_vertical (V : Frame n) (c : Coeff) (i : Fin n) :
    deriv (deriv (fun s => weighted (adjust a r j hd)
      (param (V,c), flow V (vertical i) s))) 0 = 0 := by
  have he : (fun s => weighted (adjust a r j hd)
      (param (V,c), flow V (vertical i) s)) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [error_vertical a V r j i hd, error_vertical 0 V r j i hd] with s h k
    simp [weighted, adjust, param, h, k]
  simpa using he.deriv.deriv.self_of_nhds

theorem adjust_drift (V : Frame n) (c : Coeff) :
    matrixDrift direction (adjust a r j hd) (V,c) V = 0 := by
  have H := horizontal_mul (V r) (V r) j j
  simp only [ite_true, horizontalNoise, ← sq] at H
  rw [matrixDrift, operator_split]
  simp only [matrixOperator, adjust_vertical, adjust_second, ← Complex.ofReal_sum,
    ← Finset.mul_sum, ← Complex.im_sum, div_pow, ← Finset.sum_div, H, zero_div,
    Complex.zero_im, mul_zero, Complex.ofReal_zero, Finset.sum_const_zero, add_zero]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n}

theorem adjust_vanish [IsProbabilityMeasure P] (p : ContinuousFrame P ℱ U)
    (problem : MatrixProblem direction P ℱ U) {T : ℝ} (M : Mesh T) (ht : 0 ≤ T) :
    TendstoInMeasure P (meshSum (view (adjust a r j hd)) U M) atTop (fun _ => 0) := by
  have hs : ContDiff ℝ 2 (adjust a r j hd) :=
    (error_smooth a r j hd).add (contDiff_const.mul (error_smooth 0 r j hd))
  have h := matrix_flat hs (by intro V; simp [adjust, error_self]) (adjust_drift a r j hd) p problem
  have hc : CompactSpace (Frame n) := inferInstance
  exact @Flat.vanish (Frame n) Ω _ hc _ P _ ℱ U T _ _ h M ht


theorem endpoints_close [IsProbabilityMeasure P] (p : ContinuousFrame P ℱ U)
    (problem : MatrixProblem direction P ℱ U) (hc : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → InChart (U t ω) r)
    {T : ℝ} (M : Mesh T) (ht : 0 ≤ T) :
    Close P (partitionSum a r j (affine U r) M) (partitionSum 0 r j (affine U r) M) := by
  let X := partitionSum a r j (affine U r) M
  let Y := partitionSum 0 r j (affine U r) M
  have H : TendstoInMeasure P (fun N ω => X N ω - Y N ω) atTop (fun _ => 0) := by
    refine tendsto_of_agree ?_ (fun k => adjust_vanish a r j (scale_pos k) p problem M ht) ?_
    · intro k N
      have hs : ContDiff ℝ 2 (adjust a r j (scale_pos k)) :=
        (error_smooth a r j _).add (contDiff_const.mul (error_smooth 0 r j _))
      exact measurableSet_eq_fun (meshSum_measurable p M ht hs.continuous N)
        (measurable_const.sub ((partitionSum_measurable a r j (affine_entries p r) M N).sub
          (partitionSum_measurable 0 r j (affine_entries p r) M N)))
    · filter_upwards [p.paths,hc] with ω hp hω
      filter_upwards [mesh_agree a r j ω M ht hp hω, mesh_agree 0 r j ω M ht hp hω]
        with k hk hk'
      filter_upwards [hk,hk'] with N hN hN'
      have e : meshSum (view (adjust a r j (scale_pos k))) U M N ω =
          meshSum (view (error a r j _ (scale_pos k))) U M N ω -
          meshSum (view (error 0 r j _ (scale_pos k))) U M N ω := by
        simp only [meshSum, increments, view, adjust, neg_one_mul, ← sub_eq_add_neg,
          Finset.sum_sub_distrib]
      rw [e,hN,hN']
      unfold X Y
      abel
  intro ε hε
  simpa only [X, Y, sub_zero] using tendstoInMeasure_iff_measureReal_norm.mp H ε hε

theorem unitary_endpoint_iff [IsProbabilityMeasure P] (p : ContinuousFrame P ℱ U)
    (problem : MatrixProblem direction P ℱ U) (hc : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → InChart (U t ω) r)
    {A : ℝ → Ω → State n} :
    IsEndpointArea a P r (affine U r) A ↔ IsArea P r (affine U r) A := by
  constructor
  · intro h T ht i
    exact tendstoInMeasure_iff_measureReal_norm.mpr
      ((endpoints_close a r i p problem hc (Mesh.uniform T) ht).symm.trans
        (Z := fun _ ω => A T ω i) (tendstoInMeasure_iff_measureReal_norm.mp (h T ht i)))
  · intro h T ht i
    exact tendstoInMeasure_iff_measureReal_norm.mpr
      ((endpoints_close a r i p problem hc (Mesh.uniform T) ht).trans
        (Z := fun _ ω => A T ω i) (tendstoInMeasure_iff_measureReal_norm.mp (h T ht i)))

end FlagAreas.Area
