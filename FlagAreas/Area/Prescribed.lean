module

public import FlagAreas.Mixture.Area
public import FlagAreas.Normal.Typical

/-! Marginal area limits need neither a choice of continuous version nor a choice of mesh. -/

open Filter Topology MeasureTheory ProbabilityTheory FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas

variable {n : ℕ}

theorem cauchy_marginal (i : Fin n) :
    (limitLaw n : Measure (State n)).map (fun x => x i) =
      cauchyMeasure 0 ((n - 1 : ℕ) : ℝ≥0) := by
  unfold limitLaw
  change ((Measure.pi (fun _ : Fin n => cauchyMeasure 0 ((n - 1 : ℕ) : ℝ≥0))).map
    (WithLp.toLp 2)).map (fun x : State n => x i) = _
  rw [Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable]
  exact (measurePreserving_eval (fun _ : Fin n => cauchyMeasure 0 ((n - 1 : ℕ) : ℝ≥0)) i).map_eq

theorem cauchy_independent (n : ℕ) :
    iIndepFun (fun i : Fin n => fun x : State n => x i) (limitLaw n : Measure (State n)) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (by fun_prop)]
  simp_rw [cauchy_marginal]
  change ((Measure.pi (fun _ : Fin n => cauchyMeasure 0 ((n - 1 : ℕ) : ℝ≥0))).map
    (WithLp.toLp 2)).map (fun x : State n => fun i => x i) = _
  rw [Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable]
  exact Measure.map_id

namespace Area

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {A : ℝ → Ω → State n}

theorem IsArea.all_sums (h : IsArea P r (flagCoordinates X r) A)
    (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r) :
    AllSums P r (flagCoordinates X r) A := by
  obtain ⟨a,_,_,_,hs,_⟩ := Mixture.area_limit hn P.toProbabilityMeasure (p.random_affine hi)
  intro T ht M b j
  exact (hs T ht M b j).congr_right ((hs.left.unique h ht).mono fun _ e => congrArg (· j) e)

theorem IsArea.cauchy (h : IsArea P r (flagCoordinates X r) A)
    (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r) :
    Tendsto (fun t => P.toProbabilityMeasure.map (fun ω => t⁻¹ • A t ω)) atTop
      (𝓝 (limitLaw n)) := by
  obtain ⟨a,_,_,_,hs,hl⟩ := Mixture.area_limit hn P.toProbabilityMeasure (p.random_affine hi)
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  apply Subtype.ext
  exact Measure.map_congr ((hs.left.unique h ht).mono fun _ e => congrArg (t⁻¹ • ·) e)

end Area
end FlagAreas
