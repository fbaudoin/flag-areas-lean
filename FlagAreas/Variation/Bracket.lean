module

public import FlagAreas.Variation.Local

/-! Quadratic covariations of chart functions via their directional derivatives. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Variation

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {M : Mesh T} {r : Fin n} [IsProbabilityMeasure P]

variable {φ ψ : Mat n → ℝ} {K L : Coefficients n}
    {v w : Frame n → Fin n → Fin n → ℝ}

def rate (K L : Coefficients n) (V : Frame n) :=
  ∑ i, ∑ j, K i j V * L i j V

def observe (φ : Mat n → ℝ) (U : ℝ → Ω → Frame n) (t : ℝ) (x : Ω) :=
  φ (U t x)

theorem covariation (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hi : Inside P U r) (hφ : Smooth r φ) (hψ : Smooth r ψ)
    (hK : ∀ i j, Smooth r (K i j)) (hL : ∀ i j, Smooth r (L i j))
    (hf : ∀ V : Frame n, InChart V r → ∀ i j,
      Jet (fun s => Driver.change φ (V,flow V (D i j) s)) 0 (K i j V) (v V i j))
    (hg : ∀ V : Frame n, InChart V r → ∀ i j,
      Jet (fun s => Driver.change ψ (V,flow V (D i j) s)) 0 (L i j V) (w V i j))
    (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (Stratonovich.bracket (observe φ U) (observe ψ U) M) atTop
      (timeIntegral (rate K L) U T) := by
  let F (k : ℕ) (z : Mat n × Mat n) :=
    cutChange r (scale_pos k) φ z * cutChange r (scale_pos k) ψ z
  let R (k : ℕ) := rate (cutField r (scale_pos k) K) (cutField r (scale_pos k) L)
  have hc {f : Mat n → ℝ} (h : Smooth r f) (k : ℕ) :
      ContDiff ℝ 2 (cutChange r (scale_pos k) f) := by
    have H := h.truncate (half_pos (scale_pos k))
    exact ((mask_smooth r (scale_pos k)).comp contDiff_fst).mul
      ((H.comp contDiff_snd).sub (H.comp contDiff_fst))
  have hz (k : ℕ) : TendstoInMeasure P (meshSum (view (F k)) U M) atTop
      (timeIntegral (R k) U T) := by
    have H : Centered D (F k) (R k) := by
      refine centered_of_jets (fun V i j => Stratonovich.product_jet
        (cut_jet (scale_pos k) (fun h => hf V h i j))
        (cut_jet (scale_pos k) (fun h => hg V h i j))) ?_
      intro V
      simp only [R,rate,cutField,Driver.truncate,← Finset.mul_sum]
      ring
    apply H.converges p hp ((hc hφ k).mul (hc hψ k)) (fun V => by
      simp [F,cutChange,Driver.weighted,Driver.change]) _ ht M
    unfold R rate cutField
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((hK i j).truncate (scale_pos k)).continuous.comp continuous_subtypeVal).mul
        (((hL i j).truncate (scale_pos k)).continuous.comp continuous_subtypeVal)
  apply localize p hi ht hz
  intro k N x hx
  constructor
  · apply Finset.sum_congr rfl
    intro l hl
    have h := Finset.mem_range.mp hl
    have h₁ := hx _ (M.mem ht h.le)
    have h₂ := hx _ (M.mem ht h)
    have hd := scale_pos k
    simp only [increments,view,F,cutChange,Driver.weighted,Driver.change,Driver.truncate,
      mask_one hd h₁,mask_one (half_pos hd) ((half_le_self hd.le).trans h₁),
      mask_one (half_pos hd) ((half_le_self hd.le).trans h₂),one_mul,observe]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht] at hs
  simp only [R,rate,cutField,Driver.truncate,mask_one (scale_pos k) (hx s hs),one_mul]

end FlagAreas.Variation
