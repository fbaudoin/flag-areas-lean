module

public import FlagAreas.Geometry.AffineGenerator

/-! The Fubini–Study generator on the j-th projective column, in affine coordinates. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Projective

variable {n : ℕ} {r : Fin n} {U : Frame n} {A D : Mat n}

open Wirtinger

def affine (r j : Fin n) (M : Mat n) : Row n := fun i => M i j / M r j

def inverse (r : Fin n) (z : Row n) (i k : Fin n) : ℂ :=
  if i = r ∨ k = r then 0 else
    (1 + Complex.ofReal (∑ l ∈ Finset.univ.erase r, ‖z l‖^2)) *
      ((if i = k then 1 else 0) + z i * conj (z k))

def generator (r : Fin n) (f : Row n → ℂ) (z : Row n) : ℂ :=
  let H := fderiv ℝ (fderiv ℝ f) z
  ∑ i, ∑ k, 2 * inverse r z i k * db (firstZ H i) k

theorem restrict_column (h : InChart U r) (j : Fin n) {f : Row n → ℂ}
    (hf : ContDiffAt ℝ 2 f (affine r j U)) :
    matrixOperator direction (fun M => f (affine r j M)) U = generator r f (affine r j U) := by
  let z := affine r j U
  let H := fderiv ℝ (fderiv ℝ f) z
  let v := fun i l k => chartSpeed U r i l (k,j)
  let a := fun i l k => chartAccel U r i l (k,j)
  have hs : ∀ v w, H v w = H w v := hf.isSymmSndFDerivAt (by simp)
  have he (i l : Fin n) :
      deriv (deriv (fun s => f (affine r j (flow U (direction i l) s)))) 0 =
        H (v i l) (v i l) + fderiv ℝ f z (a i l) := by
    have H' : Jet (fun s => affine r j (flow U (direction i l) s)) z (v i l) (a i l) :=
      Jet.assemble fun k => affine_jet U r h k j i l
    exact H'.compose_second hf
  have ha : ∑ i, ∑ l, a i l = 0 := by
    ext k
    simp only [Finset.sum_apply,a,chartAccel,affine_drift U r h,Pi.zero_apply]
  have hm (i k : Fin n) : mixedCoeff r (ratios r U) (i,j) (k,j) = inverse r z i k := by
    simp [mixedCoeff,inverse,z,affine,ratios]
  unfold matrixOperator
  simp only [he,Finset.sum_add_distrib,← map_sum,ha,map_zero,add_zero]
  rw [contract H hs]
  simp only [v,chart_pure U r h,chart_conj U r h,chart_mixed U r h,hm,Finset.sum_div]
  unfold generator
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [pureCoeff,sub_self,neg_zero,mul_zero,map_zero,zero_mul,zero_add]
  unfold H z
  ring

end FlagAreas.Projective
