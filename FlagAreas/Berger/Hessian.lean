module

public import FlagAreas.Berger.Directions
public import FlagAreas.Geometry.Wirtinger

/-! The Berger covariance in ambient Euclidean coordinates. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}

open Wirtinger

def euclideanTrace (H : Hess (Fin n)) : ℂ := ∑ j,
  (H (Pi.single j 1) (Pi.single j 1) + H (Pi.single j I) (Pi.single j I))

theorem trace_eq (H : Hess (Fin n)) (hs : ∀ v w, H v w = H w v) :
    euclideanTrace H = ∑ i, ∑ j, 4 * (delta i j : ℂ) * db (firstZ H i) j := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [delta,apply_ite Complex.ofReal,ofReal_one,ofReal_zero,mul_ite,mul_one,mul_zero,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  have he (L K : (Fin n → ℂ) →L[ℝ] ℂ) (v : Fin n → ℂ) :
      ((2⁻¹ : ℂ) • (L - I • K)) v = (2⁻¹ : ℂ) * (L v - I * K v) := rfl
  simp only [db,firstZ,he]
  rw [hs (Pi.single i I) (Pi.single i 1)]
  ring_nf
  simp [I_sq]

variable (b : ℝ) (z : Row n)

theorem model_zz (i j : Fin n) : (rowModel (berger b) z).zz i j = -(b:ℂ)^2 * z i * z j := by
  simp [rowModel,berger,delta]
  ring

theorem model_zb (i j : Fin n) :
    (rowModel (berger b) z).zb i j = 2 * ↑(delta i j) + ((b:ℂ)^2-2) * z i * conj (z j) := by
  simp [rowModel,berger,delta]
  ring

theorem hessian_sum (v : Fin n → Fin n → Row n)
    (hzz : ∀ i j, (∑ k, ∑ l, v k l i * v k l j) = (rowModel (berger b) z).zz i j)
    (hzb : ∀ i j, (∑ k, ∑ l, v k l i * conj (v k l j)) = (rowModel (berger b) z).zb i j)
    (H : Hess (Fin n)) (hs : ∀ v w, H v w = H w v) :
    (∑ k, ∑ l, H (v k l) (v k l)) = euclideanTrace H - H z z +
      ((b:ℂ)^2 - 1) * H (I • z) (I • z) := by
  have hc (i j : Fin n) : (∑ k, ∑ l, conj (v k l i) * conj (v k l j)) =
      conj ((rowModel (berger b) z).zz i j) := by
    rw [← hzz]
    simp only [map_sum,map_mul]
  rw [contract H hs v,trace_eq H hs,split_quadratic H hs z,split_quadratic H hs (I • z)]
  simp only [hzz,hzb,hc,model_zz,model_zb,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,map_mul,map_neg,map_pow,conj_ofReal,conj_I]
  ring_nf
  simp [I_sq]
  ring


def round (f : Row n → ℂ) (z : Row n) :=
  let H := fderiv ℝ (fderiv ℝ f) z
  (euclideanTrace H - H z z - (2*(n:ℂ)-1) * fderiv ℝ f z z) / 2

def verticalSecond (f : Row n → ℂ) (z : Row n) :=
  fderiv ℝ (fderiv ℝ f) z (I • z) (I • z) - fderiv ℝ f z z

def generator (b : ℝ) (f : Row n → ℂ) (z : Row n) :=
  round f z + ((b:ℂ)^2-1)/2 * verticalSecond f z

theorem acceleration (U : Frame n) (r : Fin n) (D : Directions n)
    (h : matrixData D (U r) = rowModel (berger b) (U r)) :
    (∑ i, ∑ l, (fun j => entry (U r) j ((D i l)^2))) =
      (-(2*((n:ℝ)-1)) - b^2) • U r := by
  funext j
  have he := congrArg (fun c : RowData n => c.drift j) h
  simp only [matrixData,rowModel,berger,↓reduceIte,map_sum] at he
  simp only [Finset.sum_apply,Pi.smul_apply,Complex.real_smul]
  push_cast at he ⊢
  linear_combination 2 * he

theorem row_generator (U : Frame n) (r : Fin n) (D : Directions n)
    (h : matrixData D (U r) = rowModel (berger b) (U r))
    {f : Row n → ℂ} (hf : ContDiffAt ℝ 2 f (U r)) :
    matrixOperator D (fun M => f (M r)) U = generator b f (U r) := by
  let H := fderiv ℝ (fderiv ℝ f) (U r)
  have hs : ∀ v w, H v w = H w v := hf.isSymmSndFDerivAt (by simp)
  let v (i l j : Fin n) := entry (U r) j (D i l)
  let w (i l j : Fin n) := entry (U r) j ((D i l)^2)
  have he (i l : Fin n) : deriv (deriv (fun s => f (flow U (D i l) s r))) 0 =
      H (v i l) (v i l) + fderiv ℝ f (U r) (w i l) := by
    have hj : Jet (fun s => flow U (D i l) s r) (U r) (v i l) (w i l) :=
      Jet.assemble (fun j => entry_flow U _ r j)
    exact hj.compose_second hf
  have hzz (i j : Fin n) := congrArg (fun c : RowData n => c.zz i j) h
  have hzb (i j : Fin n) := congrArg (fun c : RowData n => c.zb i j) h
  have ha : (∑ i, ∑ l, w i l) = (-(2*((n:ℝ)-1)) - b^2) • U r := acceleration b U r D h
  unfold matrixOperator
  simp only [he,Finset.sum_add_distrib,← map_sum,ha,map_smul,Complex.real_smul]
  rw [hessian_sum b _ v hzz hzb H hs]
  unfold generator round verticalSecond H
  push_cast
  ring


theorem phase_jet (z : ℂ) : Jet (fun s : ℝ => cexp (↑s * I) * z) z (I*z) (-z) := by
  have he (s : ℝ) : HasDerivAt (fun t : ℝ => cexp (↑t * I)) (cexp (↑s * I) * I) s := by
    simpa using (((hasDerivAt_id' s).ofReal_comp.mul_const I).cexp)
  refine ⟨by simp,.of_forall fun s => ((he s).mul_const z).differentiableAt,?_,?_⟩
  · simpa using (he 0).mul_const z
  · have H : deriv (fun s : ℝ => cexp (↑s * I) * z) =
        fun s : ℝ => cexp (↑s * I) * I * z := funext fun s => ((he s).mul_const z).deriv
    rw [H]
    simpa [← sq,I_sq] using ((he 0).mul_const I).mul_const z

theorem vertical_eq {f : Row n → ℂ} (hf : ContDiffAt ℝ 2 f z) :
    verticalSecond f z = deriv (deriv (fun s : ℝ => f (cexp (↑s * I) • z))) 0 := by
  have hj : Jet (fun s : ℝ => cexp (↑s * I) • z) z (I • z) (-z) :=
    Jet.assemble (fun i => phase_jet (z i))
  rw [hj.compose_second hf,map_neg,verticalSecond,sub_eq_add_neg]

end FlagAreas.Berger
