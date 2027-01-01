module

public import FlagAreas.Metric.Symbol

/-! The Berger metric and its inverse in the normal and Hopf directions. -/

open Filter Topology MeasureTheory Set Matrix Complex
open FlagAreas.Geometry hiding normalized
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Metric

open FlagAreas.Normal Berger Surface
variable {n : ℕ} {b : ℝ} {f g : Row n → ℂ}

abbrev Covector (n : ℕ) := Row n →L[ℝ] ℝ
variable {z v w : Row n}

def dot (v w : Row n) := ∑ i, ((v i).re * (w i).re + (v i).im * (w i).im)

theorem dot_comm (v w : Row n) : dot v w = dot w v := by
  unfold dot
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dot_add (v w u : Row n) : dot (v+w) u = dot v u + dot w u := by
  simp only [dot,← Finset.sum_add_distrib,Pi.add_apply,add_re,add_im]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dot_sub (v w u : Row n) : dot (v-w) u = dot v u - dot w u := by
  simp only [dot,← Finset.sum_sub_distrib,Pi.sub_apply,sub_re,sub_im]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dot_smul (a : ℝ) (v w : Row n) : dot (a • v) w = a * dot v w := by
  simp only [dot,Finset.mul_sum,Pi.smul_apply,Complex.real_smul,mul_re,mul_im,ofReal_re,ofReal_im]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dot_self (v : Row n) : dot v v = ∑ i, ‖v i‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]

theorem dot_hopf (z : Row n) : dot (I • z) z = 0 := by
  simp [dot,mul_comm]

theorem hopf_unit (hz : OnSphere z) : dot (I • z) (I • z) = 1 := by
  rw [dot_self]
  simpa [OnSphere] using hz

def flat (L : Covector n) : Row n := fun i =>
  ⟨L (Pi.single i 1),L (Pi.single i I)⟩

theorem flat_dot (L : Covector n) (v : Row n) : dot (flat L) v = L v := by
  have H : ∑ i, ((v i).re • (Pi.single i (1 : ℂ) : Row n) + (v i).im • (Pi.single i I : Row n)) = v := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply,Complex.real_smul,Finset.sum_add_distrib]
  conv_rhs => rw [← H,map_sum]
  simp [dot,flat,mul_comm]

def metric (b : ℝ) (z v w : Row n) :=
  dot v w + ((b^2)⁻¹ - 1) * dot v (I • z) * dot w (I • z)

def sharp (b : ℝ) (z : Row n) (L : Covector n) :=
  flat L - L z • z + ((b^2-1) * L (I • z)) • (I • z)

theorem sharp_tangent (b : ℝ) (hz : OnSphere z) (L : Covector n) :
    dot (sharp b z L) z = 0 := by
  rw [sharp,dot_add,dot_sub,flat_dot,dot_smul,dot_self,hz,dot_smul,dot_hopf]
  ring

theorem duality (hb : b ≠ 0) (hz : OnSphere z) (hv : dot v z = 0) (L : Covector n) :
    metric b z (sharp b z L) v = L v := by
  simp only [metric,sharp,dot_add,dot_sub,flat_dot,dot_smul,dot_comm z v,hv,
    dot_comm z (I • z),dot_hopf,hopf_unit hz,dot_comm (I • z) v]
  field_simp
  ring


theorem dot_nonneg (v : Row n) : 0 ≤ dot v v := by
  rw [dot_self]
  positivity

theorem dot_zero (v : Row n) (h : dot v v = 0) : v = 0 := by
  rw [dot_self,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at h
  funext i
  simpa using h i (Finset.mem_univ _)

theorem positive (hb : b ≠ 0) (hz : OnSphere z) (hv : v ≠ 0) : 0 < metric b z v v := by
  let c := dot v (I • z)
  have he : metric b z v v = dot (v - c • (I • z)) (v - c • (I • z)) + (b^2)⁻¹*c^2 := by
    rw [dot_sub,dot_smul,dot_comm v (v - _),dot_sub,dot_smul,
      dot_comm (I • z) (v - _),dot_sub,dot_smul,hopf_unit hz,dot_comm (I • z) v]
    unfold metric c
    ring
  by_cases hc : c = 0
  · have H : 0 < dot v v := (dot_nonneg v).lt_of_ne fun h => hv (dot_zero v h.symm)
    simpa [he,hc] using H
  rw [he]
  exact add_pos_of_nonneg_of_pos (dot_nonneg _) (by positivity)

def complexify (L : Covector n) : Form n := Complex.ofRealCLM.comp L

theorem symbol_sharp (b : ℝ) (z : Row n) (L K : Covector n) :
    symbol b z (complexify L) (complexify K) = ↑(K (sharp b z L)) := by
  have H := flat_dot K (flat L)
  simp only [dot,flat] at H
  simp only [symbol,complexify,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,
    sharp,map_add,map_sub,map_smul,smul_eq_mul,← H]
  push_cast
  simp only [mul_comm]
  ring

theorem inverse_metric (hb : b ≠ 0) (hz : OnSphere z) (L K : Covector n) :
    symbol b z (complexify L) (complexify K) =
      ↑(metric b z (sharp b z K) (sharp b z L)) := by
  rw [symbol_sharp,duality hb hz (sharp_tangent _ hz L)]

end FlagAreas.Metric
