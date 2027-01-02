module

public import FlagAreas.Joint.Marginals
public import FlagAreas.Affine.Manuscript

/-! Removing the pivot row. Coordinates have exactly the dimensions of §3.2. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Affine

open Wirtinger

variable {n : ℕ}

abbrev Slots (n : ℕ) := Fin n × Fin (n+1)
abbrev Chart (n : ℕ) := Slots n → ℂ

def slot (r : Fin (n+1)) (p : Slots n) : IndexPair (n+1) := (r.succAbove p.1,p.2)

def omitRow (r : Fin (n+1)) : AffineSpace (n+1) →L[ℝ] Chart n :=
  ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (slot r p)

theorem omit_last (w : AffineSpace (n+1)) (k : Fin n) (j : Fin (n+1)) :
    omitRow (Fin.last n) w (k,j) = w (k.castSucc,j) := by
  change w ((Fin.last n).succAbove k,j) = _
  rw [Fin.succAbove_last_apply]

theorem single_slot (r : Fin (n+1)) (p : Slots n) (a : ℂ) :
    omitRow r (Pi.single (slot r p) a) = Pi.single p a := by
  have hi : Function.Injective (slot r) := by
    intro i j h
    exact Prod.ext (Fin.succAbove_right_injective (congrArg Prod.fst h)) (congrArg (fun p : IndexPair (n+1) => p.2) h)
  funext q
  change (Pi.single (slot r p) a : AffineSpace (n+1)) (slot r q) = _
  simp [Pi.single_apply,hi.eq_iff]

theorem radius_omit (r : Fin (n+1)) (z : AffineSpace (n+1)) (j : Fin (n+1)) :
    ∑ i ∈ Finset.univ.erase r, ‖z (i,j)‖^2 = ∑ i, ‖omitRow r z (i,j)‖^2 := by
  apply add_left_cancel (a := ‖z (r,j)‖^2)
  rw [Finset.add_sum_erase _ (fun i => ‖z (i,j)‖^2) (Finset.mem_univ r),Fin.sum_univ_succAbove _ r]
  rfl

theorem sum_slots (r : Fin (n+1)) (f : IndexPair (n+1) → ℂ)
    (h : ∀ j, f (r,j) = 0) : ∑ p, f p = ∑ p, f (slot r p) := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_succAbove _ r,Fintype.sum_prod_type]
  simp only [h,Finset.sum_const_zero,zero_add,slot]

theorem pullback_hessian {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : F → ℂ}
    {x : E} (hf : ContDiffAt ℝ 2 f (L x)) (u v : E) :
    fderiv ℝ (fderiv ℝ (f ∘ L)) x u v = fderiv ℝ (fderiv ℝ f) (L x) (L u) (L v) := by
  have H := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he := (H.hasFDerivAt.comp x L.hasFDerivAt).clm_comp
    (hasFDerivAt_const (𝕜 := ℝ) L x)
  have eq : fderiv ℝ (f ∘ L) =ᶠ[𝓝 x] fun y => (fderiv ℝ f (L y)).comp L := by
    filter_upwards [L.continuous.continuousAt.eventually (hf.eventually (by norm_num))] with y hy
    exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y L.hasFDerivAt).fderiv
  rw [(he.congr_of_eventuallyEq eq).fderiv]
  simp

theorem omit_apply (r : Fin (n+1)) (z : AffineSpace (n+1)) (p : Slots n) :
    omitRow r z p = z (slot r p) := rfl

theorem mixed_omit (r : Fin (n+1)) (z : AffineSpace (n+1)) (p q : Slots n) :
    mixedCoeff r z (slot r p) (slot r q) =
      if p.2 = q.2 then
        (1 + Complex.ofReal (∑ i, ‖omitRow r z (i,p.2)‖^2)) *
          ((if p.1 = q.1 then 1 else 0) + omitRow r z p * conj (omitRow r z q))
      else 0 := by
  simp only [mixedCoeff,slot,Fin.succAbove_ne,or_self,ite_false,radius_omit,
    Fin.succAbove_right_injective.eq_iff]
  rfl

theorem omit_hessian (r : Fin (n+1)) {f : Chart n → ℂ} {z : AffineSpace (n+1)}
    (hf : ContDiffAt ℝ 2 f (omitRow r z)) (p q : Slots n) :
    let H := fderiv ℝ (fderiv ℝ (f ∘ omitRow r)) z
    let K := fderiv ℝ (fderiv ℝ f) (omitRow r z)
    dz (firstZ H (slot r p)) (slot r q) = dz (firstZ K p) q ∧
    db (firstB H (slot r p)) (slot r q) = db (firstB K p) q ∧
    db (firstZ H (slot r p)) (slot r q) = db (firstZ K p) q := by
  have Z {ι : Type} [Fintype ι] [DecidableEq ι] (H : Hess ι) (i : ι) (v : ι → ℂ) :
      firstZ H i v = 2⁻¹ * (H (Pi.single i 1) v - I * H (Pi.single i I) v) := rfl
  have B {ι : Type} [Fintype ι] [DecidableEq ι] (H : Hess ι) (i : ι) (v : ι → ℂ) :
      firstB H i v = 2⁻¹ * (H (Pi.single i 1) v + I * H (Pi.single i I) v) := rfl
  simp only [dz,db,Z,B,pullback_hessian (omitRow r) hf,single_slot,and_self]

end FlagAreas.Affine
