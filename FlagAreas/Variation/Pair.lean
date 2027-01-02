module

public import FlagAreas.Variation.Bracket
public import FlagAreas.Polar.Angular

/-! Products of local two-point increments along a frame process. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Variation

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {M : Mesh T} {r : Fin n} [IsProbabilityMeasure P]

open Rotate (LocalPair trim)
variable {f g : Mat n × Mat n → ℝ} {K L : Coefficients n}
    {v w : Frame n → Fin n → Fin n → ℝ}


def energy (D : Directions n) (K L : Coefficients n) (V : Frame n) :=
  ∑ i, ∑ j, velocity K V (D i j) * velocity L V (D i j)

theorem trimmed_jet (k : ℕ)
    (hf : ∀ V : Frame n, InChart V r → ∀ i j,
      Jet (fun s => f (V,flow V (D i j) s)) 0 (velocity K V (D i j)) (v V i j))
    (V : Frame n) (i j : Fin n) :
    Jet (fun s => trim r f k (V,flow V (D i j) s)) 0
      (velocity (cutField r (scale_pos k) K) V (D i j))
      (mask r (scale_pos k) V * v V i j) := by
  rw [cut_velocity]
  by_cases hv : mask r (scale_pos k) V = 0
  · simp only [trim,Driver.weighted,hv,zero_mul]
    exact ⟨rfl,.of_forall fun _ => differentiableAt_const _,hasDerivAt_const _ _,
      by simp; exact hasDerivAt_const _ _⟩
  have hV : InChart V r := (pivotProduct_ne r V).mp
    (norm_pos_iff.mp ((half_pos (scale_pos k)).trans (mask_large _ hv)))
  simpa only [trim,Driver.weighted,mul_zero] using
    (hf V hV i j).scale (mask r (scale_pos k) V)

theorem pair_limit (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hi : Inside P U r) (hφ : LocalPair r f) (hψ : LocalPair r g)
    (hK : ∀ i j, Smooth r (K i j)) (hL : ∀ i j, Smooth r (L i j))
    (hf : ∀ V : Frame n, InChart V r → ∀ i j,
      Jet (fun s => f (V,flow V (D i j) s)) 0 (velocity K V (D i j)) (v V i j))
    (hg : ∀ V : Frame n, InChart V r → ∀ i j,
      Jet (fun s => g (V,flow V (D i j) s)) 0 (velocity L V (D i j)) (w V i j))
    (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (meshSum (view (fun z => f z * g z)) U M) atTop
      (timeIntegral (energy D K L) U T) := by
  let F (k : ℕ) (z : Mat n × Mat n) := trim r f k z * trim r g k z
  let R (k : ℕ) := energy D (cutField r (scale_pos k) K) (cutField r (scale_pos k) L)
  have hz (k : ℕ) : TendstoInMeasure P (meshSum (view (F k)) U M) atTop
      (timeIntegral (R k) U T) := by
    have H : Centered D (F k) (R k) := by
      refine centered_of_jets (fun V i j => Stratonovich.product_jet
        (trimmed_jet k hf V i j) (trimmed_jet k hg V i j)) ?_
      intro V
      simp only [R,energy,← Finset.mul_sum]
      ring
    apply H.converges p hp ((hφ.trim_smooth k).mul (hψ.trim_smooth k)) (fun V => by
      simp [F,trim,Driver.weighted,hφ.diag]) _ ht M
    have Hc {J : Coefficients n} (h : ∀ i j, Smooth r (J i j)) (i j : Fin n) :
        Continuous (fun V : Frame n => cutField r (scale_pos k) J i j V) :=
      ((h i j).truncate (scale_pos k)).continuous.comp continuous_subtypeVal
    have Hk := Hc hK
    have Hl := Hc hL
    unfold R energy velocity
    fun_prop
  apply localize p hi ht hz
  intro k N x hx
  constructor
  · apply Finset.sum_congr rfl
    intro l hl
    have h := hx _ (M.mem ht (Finset.mem_range.mp hl).le)
    simp only [increments,view,F,trim,Driver.weighted,mask_one (scale_pos k) h,one_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht] at hs
  simp only [R,energy,cut_velocity,mask_one (scale_pos k) (hx s hs),one_mul]

end FlagAreas.Variation
