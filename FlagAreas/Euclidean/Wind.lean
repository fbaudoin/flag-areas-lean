module

public import FlagAreas.Euclidean.Process

/-! The inverse squared norm clock and winding of the skew product. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Clock
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Euclidean

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}
    {r t s : ℝ} {z : Row n} {G : Ω → Pinned.Path n}

def square (z : Row n) := ∑ i, ‖z i‖ ^ 2

omit k in
theorem radial_pos (n : ℕ) (B : ℝ≥0 → Γ → ℝ) (r t : ℝ) (y : Γ) :
    0 < radial n B r t y := exp_pos _

variable {p : Ω × Γ}

omit m k in
theorem nonzero (hg : Pinned.Good z (G p.1)) (B : ℝ≥0 → Γ → ℝ) (r t : ℝ) (i : Fin n) :
    process B r G t p i ≠ 0 :=
  smul_ne_zero (radial_pos _ _ _ _ _).ne' (hg.2.2 _ i)

omit m k in
theorem square_eq (hg : Pinned.Good z (G p.1)) (B : ℝ≥0 → Γ → ℝ) (r t : ℝ) :
    square (process B r G t p) = radial n B r t p.2 ^ 2 := by
  simp only [square,process,Pi.smul_apply,norm_smul,Real.norm_of_nonneg
    (radial_pos n B r t p.2).le,mul_pow,← Finset.mul_sum]
  rw [show ∑ i, ‖(G p.1 (τ n B r t p.2)).1 i‖ ^ 2 = 1 from (hg.2.1 _).1,mul_one]

variable (hn : 2 ≤ n) (h : Driver Q B)
include hn h

omit m in
theorem start (hr : 0 < r) (hg : Pinned.Good z (G p.1)) :
    process B r G 0 p = r • z := by
  have he : τ n B r 0 p.2 = 0 := by
    simpa [τ,clock] using (h.regular (speed_pos hn) r p.2).zero
  simp [process,radial,radius,he,hg.1,h.start,exp_log hr]

omit m in
theorem clock_eq (hg : Pinned.Good z (G p.1)) (r : ℝ) (ht : 0 ≤ t) :
    τ n B r t p.2 = ∫ s in (0:ℝ)..t, (square (process B r G s p))⁻¹ := by
  rw [τ,max_eq_left ht,h.identity r (speed_pos hn) ht]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht] at hu
  simp only [square_eq hg,radial,τ,max_eq_left hu.1]

omit m in
theorem winding (hg : Pinned.Good z (G p.1)) (r : ℝ) (ht : 0 ≤ t) :
    wind (process B r G) t p = ζ B r G t p := by
  ext i
  let L (s : ℝ) : ℂ := ↑(log ‖process B r G s p i‖) +
    ↑(Complex.arg (z i) + ζ B r G s p i) * Complex.I
  have hL : Continuous L := by
    have hc := (continuous_apply i).comp (process_cont hn h r G p)
    have ha : Continuous (fun s => ζ B r G s p i) :=
      (continuous_apply i).comp ((Bridge.coords_cont n).comp
        ((G p.1).continuous.snd.comp (τ_cont hn h r p.2)))
    exact (hc.norm.log (fun s => norm_ne_zero_iff.mpr (nonzero hg B r s i))).ofReal.add
      ((continuous_const.add ha).ofReal.mul continuous_const)
  have he (s : ℝ) : Complex.exp (L s) = process B r G s p i := by
    unfold L
    rw [Complex.exp_add,← Complex.ofReal_exp,
      Real.exp_log (norm_pos_iff.mpr (nonzero hg B r s i))]
    simp only [process,ζ,angle,Pi.smul_apply,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (radial_pos n B r s p.2).le,Complex.ofReal_mul,
      mul_assoc,(hg.2.1 _).2 i,Complex.real_smul]
  have h₀ : ζ B r G 0 p = 0 := by
    have he' : τ n B r 0 p.2 = 0 := by
      simpa [τ,clock] using (h.regular (speed_pos hn) r p.2).zero
    simp [ζ,angle,he',hg.1]
  change increment (fun s => process B r G s p i) (max t 0) = _
  rw [max_eq_left ht,increment_eq ht hL.continuousOn (fun s _ => he s)]
  simp [L,h₀]

end FlagAreas.Euclidean
