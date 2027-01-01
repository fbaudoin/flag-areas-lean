module

public import FlagAreas.Gaussian.Model
public import FlagAreas.Berger.Process
public import FlagAreas.Simplex.Support

/-! Conditional variance of Berger windings and its uniform lower bound. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}


open Gaussian Dirichlet

variable {b : ℝ} {x : Coord n} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n}
    {V : Frame n} {r : Fin n}

theorem Model.charts [IsProbabilityMeasure P] (p : Model b P ℱ U) (hn : 2 ≤ n)
    (hv : InChart V r) (init : ∀ᵐ ω ∂P, U 0 ω = V) :
    ChartModel P ℱ U r (berger b) (initialAngles V r) :=
  ⟨p.cont,p.interior hn hv init,p.nonexit hn hv init,
    fun X => ⟨_,berger_data b r X⟩,(p.log_paths hn hv init).mono fun _ h => h.1,
    fun hf => p.chart hn hv init hf⟩

theorem cov_eq (b : ℝ) (hx : inside x) (i j : Fin n) :
    Gaussian.cov (berger b) x i j =
      (if i = j then 1 / x i else 0) + (b^2 - 1) := by
  by_cases e : i = j
  · subst j
    simp only [Gaussian.cov,jointData,berger,ite_true]
    have h := hx.1 i
    field_simp
    ring
  · simp [Gaussian.cov,jointData,berger,e]
    ring

theorem potential_eq (b : ℝ) (u : Coord n) (hx : inside x) :
    potential (berger b) u x =
      ((∑ i, u i ^ 2 / x i) + (b^2-1) * (∑ i, u i)^2) / 2 := by
  simp only [potential,quadratic,cov_eq b hx,add_mul,Finset.sum_add_distrib,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [sq,← Finset.mul_sum,← Finset.sum_mul]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem weighted_sum_le (u : Coord n) (hx : inside x) :
    (∑ i, u i)^2 ≤ ∑ i, u i ^ 2 / x i := by
  let S := ∑ i, u i
  have H (i : Fin n) : (u i - S * x i)^2 / x i =
      u i^2 / x i - 2*S*u i + S^2*x i := by
    have := hx.1 i
    field_simp
    ring
  have h : 0 ≤ ∑ i, (u i - S * x i)^2 / x i :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hx.1 i).le
  simp only [H,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hx.2] at h
  unfold S at h
  linarith

def floorRate (b : ℝ) (u : Coord n) := min 1 (b^2) * (∑ i, u i^2) / 2

theorem potential_lower (b : ℝ) (u : Coord n) (hx : inside x) :
    floorRate b u ≤ potential (berger b) u x := by
  rw [potential_eq b u hx,floorRate]
  have H : (∑ i, u i^2) ≤ ∑ i, u i^2 / x i := by
    refine Finset.sum_le_sum fun i _ => (le_div_iff₀ (hx.1 i)).mpr ?_
    exact mul_le_of_le_one_right (sq_nonneg _) (hx.simplex.1 i).2
  rcases le_total 1 (b^2) with h|h
  · rw [min_eq_left h]
    linarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (∑ i, u i))]
  · rw [min_eq_right h]
    linarith [mul_le_mul_of_nonneg_left H (sq_nonneg b),
      mul_le_mul_of_nonpos_left (weighted_sum_le u hx) (sub_nonpos.mpr h)]

end FlagAreas.Berger
