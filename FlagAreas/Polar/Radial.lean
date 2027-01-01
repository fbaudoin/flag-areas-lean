module

public import FlagAreas.Polar.Drift

/-! The radial equation of §3.3 with explicit Brownian drivers on unordered pairs. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Polar

open Driver Rotate

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {r : Fin n} {φ : Mat n → ℝ} {K : Coefficients n} {δ : ℝ}



variable {F : Family n} {d : Rates n} {Y : Noise n Ω}

variable {C : Cov n} {V : Frame n}

def RadialEquation (P : Measure Ω) (r : Fin n) (U : ℝ → Ω → Frame n) (Y : Noise n Ω) : Prop :=
  ∀ k, Equation P U Y (mass r k) (radial r k) (drift r k)

theorem radial_equation (h : Transform P ℱ U (twist r) Y) (hc : Symmetric c)
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U) (hi : Inside P U r)
    (hD : Standard D) (hm : ∀ W : Frame n, matrixData D (W r) = rowModel C (W r)) :
    RadialEquation P r U Y := by
  intro k T ht M
  refine h.transfer (rotation r hc) p hp hi (radial_smooth r k) (pull_radial r k) ht M ?_
  have hφ := mass_smooth r k
  have hf : ContDiff ℝ 2 (change (mass r k)) :=
    (hφ.comp contDiff_snd).sub (hφ.comp contDiff_fst)
  have H := (remainderTerm_centered hD.skew (mass_jet r k hD)
    (fun V => acceleration_sum r k V (hm V))).converges p hp
    (remainderTerm_smooth hf (massField_smooth r k))
    (remainderTerm_diag (fun V => sub_self _)) (drift_cont r k) ht M
  let Z x := mass r k (U T x) - mass r k (U 0 x)
  have he : TendstoInMeasure P (fun _ : ℕ => Z) atTop Z := by
    simp [tendstoInMeasure_iff_measureReal_norm]; intro ε he; simp [he.not_ge]
  refine (Driver.sub he H).congr' ?_ .rfl
  filter_upwards [M.finish] with N hN
  filter_upwards with x
  simp only [meshSum,increments,view,remainderTerm,Finset.sum_sub_distrib,Z]
  simp only [change]
  rw [Finset.sum_range_sub (fun j => mass r k (U (M.time N j) x)),M.start,hN,sub_sub_cancel]

theorem radial_exists (b : Solution P ℱ U B c a) (hc : Symmetric c)
    (hp : MatrixProblem D P ℱ U) (hi : Inside P U r)
    (hD : Standard D) (hm : ∀ W : Frame n, matrixData D (W r) = rowModel C (W r)) :
    ∃ Y, Transform P ℱ U (twist r) Y ∧ Brownian P ℱ Y c ∧ RadialEquation P r U Y := by
  obtain ⟨Y,h,hb⟩ := (rotation r hc).exists b.recover b.drivers b.continuous hp hi
  exact ⟨Y,h,hb,radial_equation h hc b.continuous hp hi hD hm⟩

end FlagAreas.Polar
