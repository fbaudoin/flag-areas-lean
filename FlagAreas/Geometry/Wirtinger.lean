module

public import FlagAreas.Geometry.Chain
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Wirtinger coordinates for a real Hessian acting on complex vectors. -/

open Filter Topology Complex
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Geometry

theorem Jet.compose_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {x v w : E} (h : Jet u x v w) {f : E → ℂ}
    (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (fun s => f (u s))) 0 =
      fderiv ℝ (fderiv ℝ f) x v v + fderiv ℝ f x w := by
  rw [← h.value] at hf
  have H := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he := (H.hasFDerivAt.comp_hasDerivAt 0 h.velocity).clm_apply h.acceleration
  rw [h.velocity.deriv, Function.comp_apply, h.value] at he
  refine (he.congr_of_eventuallyEq ?_).deriv
  filter_upwards [h.regular, h.velocity.continuousAt.eventually (hf.eventually (by norm_num))]
    with s hs h'
  exact ((h'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt).deriv

theorem Jet.assemble {ι : Type*} [Fintype ι] {u : ℝ → ι → ℂ} {x v w : ι → ℂ}
    (h : ∀ i, Jet (fun s => u s i) (x i) (v i) (w i)) : Jet u x v w := by
  have hr := eventually_all.mpr fun i => (h i).regular
  refine ⟨funext fun i => (h i).value, hr.mono (fun _ hs => differentiableAt_pi.mpr hs),
    hasDerivAt_pi.mpr fun i => (h i).velocity, ?_⟩
  have hd : HasDerivAt (fun s i => deriv (fun r => u r i) s) w 0 :=
    hasDerivAt_pi.mpr fun i => (h i).acceleration
  exact hd.congr_of_eventuallyEq (hr.mono fun _ hs => deriv_pi hs)

namespace Wirtinger

abbrev Hess (ι : Type*) := (ι → ℂ) →L[ℝ] (ι → ℂ) →L[ℝ] ℂ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def dz (L : (ι → ℂ) →L[ℝ] ℂ) (i : ι) :=
  (L (Pi.single i 1) - I * L (Pi.single i I)) / 2

def db (L : (ι → ℂ) →L[ℝ] ℂ) (i : ι) :=
  (L (Pi.single i 1) + I * L (Pi.single i I)) / 2

theorem split_linear (L : (ι → ℂ) →L[ℝ] ℂ) (v : ι → ℂ) :
    L v = ∑ i, (v i * dz L i + conj (v i) * db L i) := by
  have H : ∑ i, ((v i).re • (Pi.single i (1 : ℂ) : ι → ℂ) + (v i).im • (Pi.single i I : ι → ℂ)) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, Complex.real_smul, Finset.sum_add_distrib]
  conv_lhs => rw [← H, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, dz, db]
  apply Complex.ext <;> simp <;> ring

def firstZ (H : Hess ι) (i : ι) : (ι → ℂ) →L[ℝ] ℂ :=
  (2⁻¹ : ℂ) • (H (Pi.single i 1) - I • H (Pi.single i I))

def firstB (H : Hess ι) (i : ι) : (ι → ℂ) →L[ℝ] ℂ :=
  (2⁻¹ : ℂ) • (H (Pi.single i 1) + I • H (Pi.single i I))

omit [Fintype ι] in
theorem mixed (H : Hess ι) (hs : ∀ v w, H v w = H w v) (i j : ι) :
    dz (firstB H i) j = db (firstZ H j) i := by
  have he (L K : (ι → ℂ) →L[ℝ] ℂ) (v : ι → ℂ) : ((2⁻¹ : ℂ) • (L + I • K)) v = (2⁻¹ : ℂ) * (L v + I * K v) := rfl
  have he' (L K : (ι → ℂ) →L[ℝ] ℂ) (v : ι → ℂ) : ((2⁻¹ : ℂ) • (L - I • K)) v = (2⁻¹ : ℂ) * (L v - I * K v) := rfl
  simp only [dz, db, firstZ, firstB, he, he']
  rw [hs (Pi.single i 1) (Pi.single j 1), hs (Pi.single i I) (Pi.single j 1),
    hs (Pi.single i 1) (Pi.single j I), hs (Pi.single i I) (Pi.single j I)]
  ring


theorem split_quadratic (H : Hess ι) (hs : ∀ v w, H v w = H w v) (v : ι → ℂ) :
    H v v = ∑ i, ∑ j, (v i * v j * dz (firstZ H i) j +
      conj (v i) * conj (v j) * db (firstB H i) j +
      2 * (v i * conj (v j)) * db (firstZ H i) j) := by
  have he (i : ι) : dz (H v) i = firstZ H i v := by
    rw [dz, hs v, hs v]
    change _ = (2⁻¹ : ℂ) * (H (Pi.single i 1) v - I * H (Pi.single i I) v)
    ring
  have he' (i : ι) : db (H v) i = firstB H i v := by
    rw [db, hs v, hs v]
    change _ = (2⁻¹ : ℂ) * (H (Pi.single i 1) v + I * H (Pi.single i I) v)
    ring
  rw [split_linear (H v) v]
  simp only [he, he']
  simp_rw [fun i => split_linear (firstZ H i) v, fun i => split_linear (firstB H i) v,
    mixed H hs]
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, ← mul_assoc]
  have h : ∑ i, ∑ j, conj (v i) * v j * db (firstZ H j) i =
      ∑ i, ∑ j, v i * conj (v j) * db (firstZ H i) j := by
    rw [Finset.sum_comm]
    simp only [mul_comm (conj _) (v _)]
  rw [h]
  simp only [two_mul, add_mul, Finset.sum_add_distrib]
  abel

theorem contract {κ : Type*} [Fintype κ] (H : Hess ι) (hs : ∀ v w, H v w = H w v)
    (v : κ → κ → ι → ℂ) :
    ∑ k, ∑ l, H (v k l) (v k l) =
      ∑ i, ∑ j, ((∑ k, ∑ l, v k l i * v k l j) * dz (firstZ H i) j +
        (∑ k, ∑ l, conj (v k l i) * conj (v k l j)) * db (firstB H i) j +
        2 * (∑ k, ∑ l, v k l i * conj (v k l j)) * db (firstZ H i) j) := by
  simp_rw [split_quadratic H hs]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_comm.trans
  conv_lhs =>
    arg 2; ext l
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2; ext l
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Wirtinger
end FlagAreas.Geometry
