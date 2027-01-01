module

public import FlagAreas.Girsanov.Predict
public import FlagAreas.Girsanov.Grid

/-! Exact joint characteristic and likelihood identity before passing to the limit. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Girsanov

open Driver Rotate ProbabilityTheory

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {R : ℝ → Ω → Rotate.Vector n} {u : Rotate.Vector n}

theorem mean (b : Brownian P ℱ B c) (h : Observed ℱ R)
    (hs : 0 ≤ s) (ht : 0 ≤ T) {Z : Ω → ℂ}
    (hz : Measurable[ℱ s.toNNReal] Z) (hi : Integrable Z P)
    (u : Rotate.Vector n) (M : Mesh T) (N j : ℕ) :
    Integrable (fun x => Z x * multiplier c R B u s M N j x) P ∧
    (∫ x, Z x * multiplier c R B u s M N j x ∂P) =
      (∫ x, Z x ∂P) * ↑(Real.exp (-Rotate.rate c u * M.time N j)) := by
  induction j with
  | zero =>
    simp [multiplier,argument,changeLog,Rotate.running,accum,dot,Driver.delta,wave,M.start,hi]
  | succ j ih =>
    have hj := M.nonneg ht N j
    have hs' := add_nonneg hj hs
    have hz' : Measurable[ℱ (M.time N j+s).toNNReal]
        (fun x => Z x * multiplier c R B u s M N j x) := by
      have ha := hz.mono (ℱ.mono (Real.toNNReal_mono (show s ≤ M.time N j+s by linarith))) le_rfl
      have hb := mult_meas b h hs ht M N j u
      let _ := ℱ (M.time N j+s).toNNReal
      exact ha.mul hb
    have K := predict b hs' (add_le_add_left (M.step ht N j) s) (h _ hs') hz' ih.1 u
    simp only [next,← mul_assoc]
    refine ⟨K.1,K.2.trans ?_⟩
    rw [ih.2,mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
    congr 3
    ring

end FlagAreas.Girsanov
