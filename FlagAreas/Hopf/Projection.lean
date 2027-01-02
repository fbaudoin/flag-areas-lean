module

public import FlagAreas.Unitary.Problem
public import FlagAreas.Metric.Tensor

/-! The inverse metric of the last-row projection at Berger speed √2. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold
open scoped FlagAreas.Unitary

@[expose] public noncomputable section

namespace FlagAreas.Hopf

open Berger Wirtinger Bundle
open FlagAreas.Metric (dot Covector symbol complexify sharp)
open FlagAreas.Unitary (Tangent velocity axesU)
attribute [local instance] Unitary.tanNormable
attribute [local instance high] Riemann.matrixTopology
variable {n : ℕ} {U : Frame n} {r : Fin n} {z v w : Row n}

def speed := Real.sqrt 2


theorem speed_ne : speed ≠ 0 := by unfold speed; positivity

theorem data (U : Frame n) (r : Fin n) :
    matrixData direction (U r) = rowModel (berger speed) (U r) := by
  rw [unitary_data]
  have E : (berger speed : Angular n) = delta := by
    funext j k
    simp [berger,speed,Real.sq_sqrt,delta]
  rw [E]

def push (U : Frame n) (r : Fin n) : Tangent U →ₗ[ℝ] Row n where
  toFun v := velocity U v r
  map_add' v w := by simp; rfl
  map_smul' c v := by simp; rfl

theorem push_axis (U : Frame n) (r i j k : Fin n) :
    push U r (axesU U (i,j)) k = entry (U r) k (direction i j) := by
  change velocity U (axesU U (i,j)) r k = _
  rw [Unitary.velocity_eq,Unitary.axesU,ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem symbol_sum (U : Frame n) (r : Fin n) (L K : Metric.Form n) :
    (∑ p, L (push U r (axesU U p)) * K (push U r (axesU U p))) =
      symbol speed (U r) L K := by
  have H := data U r
  let V (i j : Fin n) := push U r (axesU U (i,j))
  have he := hessian_sum speed (U r) V
    (fun i j => by simp only [V,push_axis];exact congrArg (fun c : RowData n => c.zz i j) H)
    (fun i j => by simp only [V,push_axis];exact congrArg (fun c : RowData n => c.zb i j) H)
    (Metric.symm L K) (by intro v w;rw [Metric.symm_eval,Metric.symm_eval];ring)
  have hd (v : Row n) : Metric.symm L K v v = 2 * (L v * K v) := by rw [Metric.symm_eval];ring
  simp only [euclideanTrace,hd,← mul_add,← Finset.mul_sum,V] at he
  rw [Fintype.sum_prod_type]
  unfold symbol
  linear_combination he / 2


def dual (U : Frame n) (r : Fin n) (L : Covector n) : Tangent U :=
  ∑ p, L (push U r (axesU U p)) • axesU U p

theorem dual_apply (U : Frame n) (r : Fin n) (L K : Covector n) :
    K (push U r (dual U r L)) = K (sharp speed (U r) L) := by
  have H := symbol_sum U r (complexify L) (complexify K)
  rw [Metric.symbol_sharp] at H
  apply Complex.ofReal_injective
  rw [← H]
  simp [dual,map_sum,Metric.complexify]

theorem push_dual (U : Frame n) (r : Fin n) (L : Covector n) :
    push U r (dual U r L) = sharp speed (U r) L := by
  funext j
  apply Complex.ext
  · exact dual_apply U r L (Complex.reCLM.comp (ContinuousLinearMap.proj j))
  · exact dual_apply U r L (Complex.imCLM.comp (ContinuousLinearMap.proj j))

theorem dual_inner (U : Frame n) (r : Fin n) (L : Covector n) (a : Tangent U) :
    inner ℝ (dual U r L) a = L (push U r a) := by
  have h : a ∈ Submodule.span ℝ (range (axesU U)) := by rw [Unitary.span];trivial
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p,rfl⟩ := hx
    simp [dual,sum_inner,real_inner_smul_left,orthonormal_iff_ite.mp (Unitary.orthonormal U)]
  | zero => simp
  | add v w _ _ hv hw => rw [inner_add_right,hv,hw,map_add,map_add]
  | smul a v _ hv => rw [real_inner_smul_right,hv,map_smul,map_smul,smul_eq_mul]

end FlagAreas.Hopf
