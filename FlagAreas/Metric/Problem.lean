module

public import FlagAreas.Metric.Weak
public import FlagAreas.JointProblem

/-! The Berger process solves the intrinsic weak Laplacian martingale problem. -/

open Filter Topology MeasureTheory Set Matrix Complex
open FlagAreas.Geometry hiding normalized
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Metric

open FlagAreas.Normal Berger Surface
variable {n : ℕ} {b : ℝ} {f g : Row n → ℂ}

variable {z v w : Row n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {Z : ℝ → Ω → Row n}

theorem real_test {F : Row n → ℝ} (p : Diffusion b P ℱ Z) (hF : ContDiff ℝ 2 F) :
    LocalTest P ℱ (fun t ω => F (Z t ω)) (fun t ω => laplacian b F (Z t ω) / 2) := by
  obtain ⟨τ,hτ,M,hm,heq⟩ := p.tests _ (extend_smooth hF)
  refine ⟨τ,hτ,fun k t ω => (M k t ω).re,fun k => ?_,?_⟩
  · constructor
    · intro t
      exact Complex.continuous_re.comp_stronglyMeasurable ((hm k).stronglyMeasurable t)
    · intro i j hij
      have hc := Complex.reCLM.comp_condExp_comm (m := ℱ i) ((hm k).integrable j)
      simp only [Function.comp_def,Complex.reCLM_apply] at hc
      exact hc.symm.trans (((hm k).condExp_ae_eq hij).mono fun ω he => congrArg Complex.re he)
  filter_upwards [heq,p.paths] with ω h hw
  intro k t
  let G (s : ℝ) := generator b (extend F) (Z (max s 0) ω)
  have hc : Continuous G := (generator_cont b (extend_smooth hF)).comp
    (hw.1.comp_continuous (continuous_id.max continuous_const) (fun s => le_max_right s 0))
  have he (z : Row n) : laplacian b F z / 2 = (generator b (extend F) z).re := by
    simp [laplacian,mul_re]
  simp only [h,compensated,accumulated,sub_re,extend,ofReal_re,he]
  have hi := Complex.reCLM.intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (min t (τ k ω) : ℝ≥0))
  exact congrArg (fun x => F (Z (min t (τ k ω) : ℝ≥0) ω) - x) hi.symm

theorem weak_problem (hn : 0 < n) (hb : b ≠ 0) (p : Diffusion b P ℱ Z)
    {F L : Row n → ℝ} (hF : ContDiff ℝ 2 F) (h : Weak b F L) :
    LocalTest P ℱ (fun t ω => F (Z t ω)) (fun t ω => L (Z t ω) / 2) := by
  apply (real_test p hF).congr
  filter_upwards [p.paths] with ω hw t ht
  exact ⟨rfl,by rw [unique hn hb hF h (hw.2 t ht)]⟩


structure Problem (b : ℝ) (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (Z : ℝ → Ω → Row n) :
    Prop where
  observed : ∀ s : ℝ, 0 ≤ s → Measurable[ℱ s.toNNReal] (Z s)
  paths : ∀ᵐ ω ∂P, ContinuousOn (fun s => Z s ω) (Ici 0) ∧ ∀ s, 0 ≤ s → OnSphere (Z s ω)
  tests : ∀ F L : Row n → ℝ, ContDiff ℝ 2 F → Weak b F L →
    LocalTest P ℱ (fun t ω => F (Z t ω)) (fun t ω => L (Z t ω) / 2)

theorem problem (hn : 0 < n) (hb : b ≠ 0) (p : Diffusion b P ℱ Z) :
    Problem b P ℱ Z :=
  ⟨p.observed,p.paths,fun _ _ hF h => weak_problem hn hb p hF h⟩

theorem along_comp (L : ℂ →L[ℝ] ℂ) {F : Mat n → ℂ} (h : ContDiff ℝ 1 F) (A : Mat n) :
    along A (L ∘ F) = L ∘ along A F := by
  funext M
  unfold along
  erw [(L.hasFDerivAt.comp M (h.differentiable (by norm_num) M).hasFDerivAt).fderiv]
  rfl

theorem natural (L : ℂ →L[ℝ] ℂ) (b : ℝ) (hn : 0 < n)
    (hf : ContDiff ℝ 2 f) (hz : OnSphere z) :
    2 * generator b (L ∘ f) z = L (2 * generator b f z) := by
  let r : Fin n := ⟨0,hn⟩
  obtain ⟨U,hU⟩ := completion r hz
  have he : column r (flipFrame U) = z := hU
  rw [← he,← lap_lift _ r b (L.contDiff.comp hf),← lap_lift _ r b hf]
  have h := lift_smooth r hf
  rw [lap_eq _ (lift_smooth r (L.contDiff.comp hf)),lap_eq _ h]
  change (∑ i, ∑ j, along (basis b i j) (along (basis b i j) (L ∘ lift r f)) _) = _
  simp only [along_comp L (h.of_le (by norm_num)),along_comp L (along_contDiff h _),
    Function.comp_apply,map_sum]

theorem component (L : ℂ →L[ℝ] ℝ) (b : ℝ) (hn : 0 < n)
    (hf : ContDiff ℝ 2 f) (hz : OnSphere z) :
    laplacian b (L ∘ f) z / 2 = L (generator b f z) := by
  have H := natural (Complex.ofRealCLM.comp L) b hn hf hz
  change 2 * generator b (extend (L ∘ f)) z = ↑(L (2 * generator b f z)) at H
  rw [laplacian,H,ofReal_re,two_mul,map_add,add_self_div_two]

end FlagAreas.Metric
