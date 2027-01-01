module

public import FlagAreas.Girsanov.Gaussian

/-! A complex version of Scheffé's lemma for the tilted characteristic functions. -/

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

omit [IsProbabilityMeasure P] in
theorem scheffe {F : ℕ → Ω → ℂ} {f : Ω → ℂ}
    (hi : ∀ i, Integrable (F i) P) (hf : Integrable f P)
    (he : ∀ i, (∫ x, ‖F i x‖ ∂P) = ∫ x, ‖f x‖ ∂P)
    (ha : ∀ᵐ x ∂P, Tendsto (fun i => F i x) atTop (𝓝 (f x))) :
    Tendsto (fun i => ∫ x, F i x ∂P) atTop (𝓝 (∫ x, f x ∂P)) := by
  let G (i : ℕ) (x : Ω) := ‖F i x‖ + ‖f x‖ - ‖F i x - f x‖
  have H := tendsto_integral_of_dominated_convergence (μ := P) (F := G)
    (f := fun x => ‖f x‖ + ‖f x‖) (fun x => ‖f x‖ + ‖f x‖)
    (fun i => (((hi i).norm.add hf.norm).sub ((hi i).sub hf).norm).aestronglyMeasurable)
    (hf.norm.add hf.norm)
    (fun i => .of_forall fun x => by
      unfold G
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (norm_sub_le _ _))]
      linarith [norm_sub_norm_le (F i x) (f x)])
    (ha.mono fun x hx => by
      simpa only [sub_self,norm_zero,sub_zero] using
        (hx.norm.add (tendsto_const_nhds (x := ‖f x‖))).sub
          ((hx.sub (tendsto_const_nhds (x := f x))).norm))
  have L := (tendsto_const_nhds (x := ∫ x, ‖f x‖ + ‖f x‖ ∂P)).sub H
  rw [sub_self] at L
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) L
  unfold G
  rw [integral_sub (f := fun x => ‖F i x‖ + ‖f x‖) (g := fun x => ‖F i x - f x‖) ((hi i).norm.add hf.norm) ((hi i).sub hf).norm, integral_add (hi i).norm hf.norm,integral_add hf.norm hf.norm,he,sub_sub_cancel,← integral_sub (hi i) hf]
  exact norm_integral_le_integral_norm (fun x => F i x - f x)

end FlagAreas.Girsanov
