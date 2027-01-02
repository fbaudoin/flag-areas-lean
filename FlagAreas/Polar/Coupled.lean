module

public import FlagAreas.Polar.Affine
public import FlagAreas.Algebra.Complex

/-! The affine equation driven by the same Brownian family as the masses and angles. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Polar

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {r : Fin n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

open Driver Rotate
variable {Y B : Noise n Ω} {c : Rates n} {D : Directions n} {a : ℝ}


theorem smooth_close {K : Coefficients n} (h : ∀ i j, Smooth r (K i j))
    (b : Developed P ℱ U B) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hi : Inside P U r) (ht : 0 ≤ T) (M : Mesh T) :
    Close P (itoSum K U B M) (meshSum (view (Driver.firstOrder K)) U M) := by
  refine Rotate.compare p hi ht M M (fun k => b.approximate p hp (K := cutField r (scale_pos k) K)
    (fun i j => (h i j).truncate _) ht M) ?_ ?_
  · intro k N x hx
    apply ito_eq
    intro i j l hl
    simp [cutField,truncate,mask_one (scale_pos k) (hx N l hl.le)]
  intro k N x hx
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [increments,view,Driver.firstOrder,Driver.weighted,cutField,truncate,
    mask_one (scale_pos k) (hx N j (Finset.mem_range.mp hj).le)]

theorem Equations.affine_probe (h : Equations P ℱ r U Y c)
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U) (hd : Standard D)
    (hc : Symmetric c) (k j : Fin n) (L : ℂ →L[ℝ] ℝ) (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (itoSum (affine r k j L) U Y M) atTop
      (fun x => L (chart (U T x) r k j) - L (chart (U 0 x) r k j)) := by
  obtain ⟨B,hB⟩ := developed_exists p hp
  refine h.transform.transfer (rotation r hc) p hp h.inside (affine_smooth r k j L)
    (pull_affine r k j L) ht M ?_
  exact near (smooth_close (ratioField_smooth r k j L) hB p hp h.inside ht M).symm
    (hB.affine r p hp hd h.inside k j L T ht M)

def affineSum (r k j : Fin n) (U : ℝ → Ω → Frame n) (Y : Noise n Ω)
    (M : Mesh T) (N : ℕ) (x : Ω) :=
  ∑ i, ∑ l, ∑ b ∈ Finset.range (M.size N),
    (Y i l (M.time N (b+1)) x - Y i l (M.time N b) x) •
      pairCoeff r k j i l (U (M.time N b) x)

theorem Equations.affine_limit (h : Equations P ℱ r U Y c)
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U) (hd : Standard D)
    (hc : Symmetric c) (k j : Fin n) (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (affineSum r k j U Y M) atTop
      (fun x => chart (U T x) r k j - chart (U 0 x) r k j) := by
  have H (L : ℂ →L[ℝ] ℝ) : TendstoInMeasure P (fun N x => L (affineSum r k j U Y M N x)) atTop
      (fun x => L (chart (U T x) r k j - chart (U 0 x) r k j)) := by
    refine (h.affine_probe p hp hd hc k j L ht M).congr
      (fun N => .of_forall fun x => ?_) (.of_forall fun x => (map_sub L _ _).symm)
    simp only [affineSum,itoSum,ito,affine,map_sum,map_smul,smul_eq_mul,mul_comm]
  exact Algebra.components (H Complex.reCLM) (H Complex.imCLM)

end FlagAreas.Polar
