module

public import FlagAreas.Scaling.Factor

/-! Joint weak convergence of scaled increments on every finite grid. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Gaussian
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Scaling

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {B : Cov n} {S T : ℝ≥0} {f : Ω → ℂ} {u : Coord n} {b : ℝ}
    [IsProbabilityMeasure P]

variable {d : ℕ} {τ : ℕ → ℝ≥0}

def product (A : ℝ → Ω → State n) (τ : ℕ → ℝ≥0) (v : ℕ → State n) (d : ℕ)
    (t : ℝ) (ω : Ω) :=
  ∏ i ∈ Finset.range d, step A (v i) (τ i) (τ (i+1)) t ω

omit [IsProbabilityMeasure P] in
theorem Model.product_meas (h : Model P ℱ Y A B) (hτ : Monotone τ)
    (v : ℕ → State n) (d : ℕ) (t : ℝ) :
    Measurable[ℱ (clock (τ d) t)] (product A τ v d t) := by
  refine Finset.measurable_fun_prod _ fun i hi => ?_
  exact (h.step_meas _ (hτ (Nat.le_succ i)) t).mono
    (ℱ.mono (clock_mono t (hτ (Finset.mem_range.mp hi)))) le_rfl

theorem Model.product_limit (h : Model P ℱ Y A B) (hτ : Monotone τ)
    (v : ℕ → State n) (d : ℕ) :
    Tendsto (fun t => ∫ ω, product A τ v d t ω ∂P) atTop
      (𝓝 (∏ i ∈ Finset.range d, factor (v i) (τ i) (τ (i+1)))) := by
  induction d with
  | zero => simp [product]
  | succ d ih =>
    have H := h.split (v d) (hτ (Nat.le_succ d)) (h.product_meas hτ v d)
      (fun t ω => by simp [product,norm_prod,step,wave_unit]) ih
    simpa only [product,Finset.prod_range_succ] using H

def scaled (A : ℝ → Ω → State n) (τ : ℕ → ℝ≥0) (d : ℕ) (t : ℝ) (ω : Ω) :
    Frequencies n d :=
  WithLp.toLp 2 (fun i => t⁻¹ • (A (clock (τ (i.val+1)) t) ω - A (clock (τ i.val) t) ω))

omit [IsProbabilityMeasure P] in
theorem Model.scaled_meas (h : Model P ℱ Y A B) (τ : ℕ → ℝ≥0) (d : ℕ) (t : ℝ) :
    Measurable (scaled A τ d t) :=
  (WithLp.measurable_toLp _ _).comp (Measurable.of_eval fun i =>
    ((h.interior.angle (clock (τ (i.val+1)) t)).sub (h.interior.angle (clock (τ i.val) t))).const_smul t⁻¹)

def target (n : ℕ) (τ : ℕ → ℝ≥0) (d : ℕ) : ProbabilityMeasure (Frequencies n d) :=
  let μ (i : Fin d) := (limitLaw n).map
    (fun z => ((τ (i.val+1) : ℝ) - τ i.val) • z)
  ⟨(Measure.pi (fun i => (μ i : Measure (State n)))).map (WithLp.toLp 2),
    (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp _ _).aemeasurable).mpr
      inferInstance⟩

theorem target_fourier (hn : 2 ≤ n) (τ : ℕ → ℝ≥0) (w : Frequencies n d) :
    charFun (target n τ d) w =
      ∏ i : Fin d, factor (w i) (τ i.val) (τ (i.val+1)) := by
  unfold target
  dsimp only [ProbabilityMeasure.coe_mk]
  rw [charFun_pi]
  exact Finset.prod_congr rfl fun i _ => by
    rw [ProbabilityMeasure.toMeasure_map,charFun_map_smul,charFun_limitLaw hn]
    rfl

theorem Model.grid (h : Model P ℱ Y A B) (hn : 2 ≤ n) (hτ : Monotone τ) (d : ℕ) :
    Tendsto (fun t => P.toProbabilityMeasure.map (scaled A τ d t)) atTop
      (𝓝 (target n τ d)) := by
  refine tendsto_iff_seq_tendsto.mpr fun times ht => ?_
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun w => ?_
  let v (i : ℕ) := if hi : i < d then w ⟨i,hi⟩ else 0
  have H := h.product_limit hτ v d
  rw [← Fin.prod_univ_eq_prod_range] at H
  rw [target_fourier hn]
  simp only [v,dite_eq_left (Fin.isLt _)] at H
  apply (H.comp ht).congr'
  refine .of_forall fun k => ?_
  let t := times k
  simp only [Function.comp_apply]
  rw [ProbabilityMeasure.toMeasure_map,charFun_apply]
  change _ = ∫ z, _ ∂P.map (scaled A τ d t)
  rw [integral_map (h.scaled_meas τ d t).aemeasurable (by fun_prop)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [product,← Fin.prod_univ_eq_prod_range,PiLp.inner_apply,
    Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ => by simp only [dite_eq_left i.isLt]; rfl

end FlagAreas.Scaling
