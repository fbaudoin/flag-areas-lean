module

public import FlagAreas.Geometry.AffineNoise
public import FlagAreas.Geometry.Wirtinger

/-! The affine generator in §3 as a sum of Wirtinger second derivatives.
The operator is one half of the paper's Laplacian. Both matrix bases
give the same answer for functions of the projected flag. -/

open Filter Topology Matrix Complex
open scoped Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Geometry

open Wirtinger

abbrev IndexPair (n : ℕ) := Fin n × Fin n
abbrev AffineSpace (n : ℕ) := IndexPair n → ℂ

variable {n : ℕ}

def ratios (r : Fin n) (M : Mat n) : AffineSpace n :=
  fun p => M p.1 p.2 / M r p.2

def pureCoeff (z : AffineSpace n) (p q : IndexPair n) : ℂ :=
  -(z (p.1,q.2) - z p) * (z (q.1,p.2) - z q)

def mixedCoeff (r : Fin n) (z : AffineSpace n) (p q : IndexPair n) : ℂ :=
  if p.1 = r ∨ q.1 = r then 0 else
    if p.2 = q.2 then
      (1 + Complex.ofReal (∑ i ∈ Finset.univ.erase r, ‖z (i,p.2)‖^2)) *
        ((if p.1 = q.1 then 1 else 0) + z p * conj (z q))
    else 0

def affineGenerator (r : Fin n) (f : AffineSpace n → ℂ) (z : AffineSpace n) : ℂ :=
  let H := fderiv ℝ (fderiv ℝ f) z
  ∑ p, ∑ q, (pureCoeff z p q * dz (firstZ H p) q +
    conj (pureCoeff z p q) * db (firstB H p) q +
    2 * mixedCoeff r z p q * db (firstZ H p) q)

variable (U : Frame n) (r : Fin n)

def chartSpeed (i l : Fin n) : AffineSpace n := fun p => affineNoise U r p.1 p.2 i l

def chartAccel (i l : Fin n) : AffineSpace n := fun p => affineAccel U r p.1 p.2 i l

theorem chart_jet (h : InChart U r) (i l : Fin n) :
    Jet (fun s => ratios r (flow U (direction i l) s)) (ratios r U)
      (chartSpeed U r i l) (chartAccel U r i l) :=
  Jet.assemble fun p => affine_jet U r h p.1 p.2 i l

theorem chart_drift (h : InChart U r) :
    ∑ i, ∑ l, chartAccel U r i l = 0 := by
  ext p
  simp only [Finset.sum_apply, chartAccel, affine_drift U r h, Pi.zero_apply]

theorem chart_pure (h : InChart U r) (p q : IndexPair n) :
    ∑ i, ∑ l, chartSpeed U r i l p * chartSpeed U r i l q =
      2 * pureCoeff (ratios r U) p q := by
  unfold chartSpeed
  rw [affine_mul U r h]
  simp only [pureCoeff, ratios, chart, Matrix.of_apply]
  ring

theorem chart_conj (h : InChart U r) (p q : IndexPair n) :
    ∑ i, ∑ l, conj (chartSpeed U r i l p) * conj (chartSpeed U r i l q) =
      2 * conj (pureCoeff (ratios r U) p q) := by
  simpa [show conj (2 : ℂ) = 2 by rw [one_add_one_eq_two.symm, map_add, map_one]]
    using congrArg (conj : ℂ → ℂ) (chart_pure U r h p q)

theorem chart_mixed (h : InChart U r) (p q : IndexPair n) :
    ∑ i, ∑ l, chartSpeed U r i l p * conj (chartSpeed U r i l q) =
      2 * mixedCoeff r (ratios r U) p q := by
  rcases p with ⟨k,j⟩
  rcases q with ⟨m,s⟩
  by_cases hk : k = r
  · simp [chartSpeed, hk, affine_pivot U r h, mixedCoeff]
  by_cases hm : m = r
  · simp [chartSpeed, hm, affine_pivot U r h, mixedCoeff]
  change ∑ i, ∑ l, affineNoise U r k j i l * conj (affineNoise U r m s i l) = _
  rw [affine_mul_conj U r h hk hm]
  by_cases hj : j = s
  · subst s; simp [mixedCoeff, hk, hm, ratios, radiusSq, chart]
  · simp [mixedCoeff, hk, hm, hj]

theorem unitary_affine_generator (h : InChart U r) {f : AffineSpace n → ℂ}
    (hf : ContDiffAt ℝ 2 f (ratios r U)) :
    matrixOperator direction (fun M => f (ratios r M)) U = affineGenerator r f (ratios r U) := by
  let z := ratios r U
  let H := fderiv ℝ (fderiv ℝ f) z
  have hs : ∀ v w, H v w = H w v := hf.isSymmSndFDerivAt (by simp)
  have he (i l : Fin n) :
      deriv (deriv (fun s => f (ratios r (flow U (direction i l) s)))) 0 =
        H (chartSpeed U r i l) (chartSpeed U r i l) + fderiv ℝ f z (chartAccel U r i l) :=
    (chart_jet U r h i l).compose_second hf
  unfold matrixOperator
  simp only [he, Finset.sum_add_distrib, ← map_sum, chart_drift U r h, map_zero, add_zero]
  rw [contract H hs]
  simp only [chart_pure U r h, chart_conj U r h, chart_mixed U r h, Finset.sum_div]
  unfold affineGenerator
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  unfold H z
  ring

theorem vertical_ratios (i : Fin n) (s : ℝ) :
    ratios r (flow U (vertical i) s) = ratios r U := by
  funext p
  rw [ratios, ratios, Area.vertical_entry, Area.vertical_entry,
    mul_div_mul_right _ _ (Complex.exp_ne_zero _)]

theorem horizontal_affine_generator (h : InChart U r) {f : AffineSpace n → ℂ}
    (hf : ContDiffAt ℝ 2 f (ratios r U)) :
    matrixOperator horizontalDir (fun M => f (ratios r M)) U = affineGenerator r f (ratios r U) := by
  rw [← unitary_affine_generator U r h hf, Area.operator_split]
  simp [vertical_ratios]

end FlagAreas.Geometry
