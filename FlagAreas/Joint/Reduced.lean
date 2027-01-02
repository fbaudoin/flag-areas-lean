module

public import FlagAreas.Affine.Laplacian

/-! The joint generator with the pivot removed, as in §4.2. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Joint

open FlagAreas.Affine Wirtinger

variable {n : ℕ} {r : Fin (n+1)} {W : FullFlag (n+1)}

abbrev SmallSpace (n : ℕ) := Chart n × Coord (n+1)

def reduce (r : Fin (n+1)) : Space (n+1) →L[ℝ] SmallSpace n :=
  (omitRow r).prodMap (ContinuousLinearMap.id ℝ _)

def turn (j : Fin (n+1)) : SmallSpace n := (0,Pi.single j 1)

def smallGenerator (F : SmallSpace n → ℂ) (z : Chart n) (a : Coord (n+1)) : ℂ :=
  let H := fderiv ℝ (fderiv ℝ F) (z,a)
  laplacian (fun w => F (w,a)) z / 2 +
    (∑ j, ∑ k, ↑(if j = k then Affine.radius z j else (1:ℝ)) * H (turn j) (turn k)) / 2 +
    ∑ j, let L := (H.flip (turn j)).comp (ContinuousLinearMap.inl ℝ (Chart n) (Coord (n+1)))
         ∑ p, let b := if p.2 = j then -I * (1 + ↑(Affine.radius z j)) * z p
                       else I * (z (p.1,j) - z p)
              b * dz L p + conj b * db L p

theorem reduce_axis (r j : Fin (n+1)) : reduce r (axis j) = turn j := rfl

theorem reduce_single (r : Fin (n+1)) (p : Slots n) (b : ℂ) :
    reduce r (Pi.single (slot r p) b,0) = (Pi.single p b,0) :=
  Prod.ext (single_slot r p b) rfl

theorem small_eq (r : Fin (n+1)) {F : SmallSpace n → ℂ} (hf : ContDiff ℝ 2 F)
    {z : AffineSpace (n+1)} (hz : ∀ j, z (r,j) = 1) (a : Coord (n+1)) :
    displayed r (F ∘ reduce r) z a = smallGenerator F (omitRow r z) a := by
  have hc : ContDiff ℝ 2 (fun w => F (w,a)) := hf.comp (contDiff_id.prodMk contDiff_const)
  have he := pullback_hessian (reduce r) (x := (z,a)) hf.contDiffAt
  have h (u v : Space (n+1)) : fderiv ℝ (fderiv ℝ (F ∘ reduce r)) (z,a) u v =
      fderiv ℝ (fderiv ℝ F) (omitRow r z,a) (reduce r u) (reduce r v) := he u v
  have e (j : Fin (n+1)) : radius r z j = Affine.radius (omitRow r z) j := radius_omit r z j
  unfold displayed smallGenerator
  dsimp only
  rw [← laplacian_eq hz hc.contDiffAt,mul_div_cancel_left₀ _ two_ne_zero]
  congr 1
  · simp only [e,h,reduce_axis]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_slots r]
    · refine Finset.sum_congr rfl fun p _ => ?_
      have hp : (slot r p).1 ≠ r := Fin.succAbove_ne r p.1
      simp only [hp,ite_false,e,dz,db,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.inl_apply,h,reduce_axis,reduce_single]
      rfl
    · intro k
      simp

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
    {X : ℝ → Ω → FullFlag (n+1)} {A : ℝ → Ω → State (n+1)}

theorem small_test (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω = W) (hw : W ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ ω ∂P, ContinuousOn (fun t => A t ω) (Ici 0))
    (ha : ∀ t : ℝ≥0, Measurable[ℱ t] (A t))
    (F : SmallSpace n → ℂ) (hf : ContDiff ℝ 2 F) :
    LocalTest P ℱ (fun t ω => F (small r (X t ω),A t ω))
      (fun t ω => smallGenerator F (small r (X t ω)) (A t ω)) := by
  apply (cylindrical (by omega) p hi hw s c ha _ (hf.comp (reduce r).contDiff)).congr
  filter_upwards [p.random_nonexit (hi.mono fun _ h => h.symm ▸ hw)] with ω e t ht
  exact ⟨rfl,small_eq r hf (pivot_one (e t ht)) (A t ω)⟩

theorem small_lift (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ ω ∂P, ContinuousOn (fun t => A t ω) (Ici 0)) :
    ∃ U : ℝ → Ω → Frame (n+1), ContinuousFrame P ℱ U ∧ MatrixProblem horizontalDir P ℱ U ∧
      ∀ᵐ ω ∂P, A 0 ω = 0 ∧ ∀ t, 0 ≤ t → projection U t ω = X t ω ∧
        ∀ j, let w := small r (X t ω)
             let b := cexp (↑(A t ω j) * I) / ↑(Real.sqrt (1 + Affine.radius w j))
             U t ω r j = b ∧ ∀ i, U t ω (r.succAbove i) j = b * w (i,j) := by
  obtain ⟨U,u,g,h⟩ := prescribed_lift (by omega) p hi s c
  refine ⟨U,u,g,?_⟩
  filter_upwards [h] with ω e
  refine ⟨e.1,fun t ht => ⟨(e.2 t ht).1,fun j => ?_⟩⟩
  have H := (e.2 t ht).2
  dsimp only [small,Affine.radius]
  rw [← radius_omit]
  constructor
  · rw [(H r j).2,(H r j).1,mul_one]
    rfl
  · intro i
    rw [(H (r.succAbove i) j).2,div_mul_eq_mul_div]
    rfl

end FlagAreas.Joint
