module

public import FlagAreas.Planar.Increment

/-! Localized errors on disjoint time intervals are orthogonal. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Planar

open Lamperti Area
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ → Ω → Row n} {z : Row n} {s t T : ℝ} {a x : ℂ} {R : ℝ}

variable [IsProbabilityMeasure P]

theorem orthogonal (p : Brownian P Z z) (i : Fin n) (hs : 0 ≤ s) (ht : s ≤ t)
    {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hvs : v ≤ s) (R : ℝ) :
    ∫ ω, step R Z i u v ω * step R Z i s t ω ∂P = 0 := by
  let A := Icc 0 s → Row n
  let f (y : A) := correction R (y ⟨u,hu,hv.trans hvs⟩ i)
    (y ⟨v,hu.trans hv,hvs⟩ i - y ⟨u,hu,hv.trans hvs⟩ i)
  let g (y : A) := y ⟨s,hs,le_rfl⟩ i
  let F (a : A × ℂ) := f a.1 * correction R (g a.1) a.2
  have hm (r : Icc 0 s) : Measurable (fun y : A => y r i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply r)
  have hf : Measurable f := (correction_meas R).comp
    ((hm _).prodMk ((hm _).sub (hm _)))
  have hg : Measurable g := hm _
  have hF : Measurable F := (hf.comp measurable_fst).mul
    ((correction_meas R).comp ((hg.comp measurable_fst).prodMk measurable_snd))
  let D (ω : Ω) := Z t ω i - Z s ω i
  have hd : Measurable D := ((measurable_pi_apply i).comp (p.obs t (hs.trans ht))).sub
    ((measurable_pi_apply i).comp (p.obs s hs))
  have hI : IndepFun (history Z s) D P :=
    (p.indep hs ht).symm.comp measurable_id (measurable_pi_apply i)
  have H := (indepFun_iff_map_prod_eq_prod_map_map (p.hist_meas s).aemeasurable
    hd.aemeasurable).mp hI
  rw [show P.map D = circular (t-s).toNNReal from increment_law p i hs ht] at H
  have hi : Integrable F ((P.map (history Z s)).prod (circular (t-s).toNNReal)) := by
    refine (integrable_const (1:ℝ)).mono' hF.aestronglyMeasurable ?_
    filter_upwards with a
    unfold F f
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bound R _ _)).trans (bound R _ _)
  have h := integral_map ((p.hist_meas s).prodMk hd).aemeasurable
    (μ := P) hF.aestronglyMeasurable
  rw [H,integral_prod _ hi] at h
  refine h.symm.trans ?_
  simp only [F,integral_const_mul,centered,mul_zero,integral_zero]


theorem squared_sum {d : ℕ → Ω → ℝ} (hm : ∀ j, Measurable (d j))
    (hb : ∀ j ω, ‖d j ω‖ ≤ 1) (ho : ∀ j k, j < k → (∫ ω, d j ω * d k ω ∂P) = 0)
    (m : ℕ) :
    Integrable (fun ω => (∑ j ∈ Finset.range m, d j ω)^2) P ∧
    (∫ ω, (∑ j ∈ Finset.range m, d j ω)^2 ∂P) =
      ∑ j ∈ Finset.range m, ∫ ω, d j ω ^ 2 ∂P := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hi (j k : ℕ) : Integrable (fun ω => d j ω * d k ω) P := by
      refine (integrable_const (1:ℝ)).mono' ((hm j).mul (hm k)).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb j ω)).trans (hb k ω)
    have hsq : Integrable (fun ω => d m ω ^ 2) P := by simpa only [sq] using hi m m
    have hc : Integrable (fun ω => ∑ j ∈ Finset.range m, d j ω * d m ω) P :=
      integrable_finsetSum _ fun _ _ => hi _ _
    have he (ω : Ω) : (∑ j ∈ Finset.range (m+1), d j ω)^2 =
        (∑ j ∈ Finset.range m, d j ω)^2 +
          2 * (∑ j ∈ Finset.range m, d j ω * d m ω) + d m ω^2 := by
      rw [Finset.sum_range_succ,← Finset.sum_mul];ring
    simp_rw [he]
    refine ⟨(ih.1.add (hc.const_mul _)).add hsq,?_⟩
    have ha : Integrable (fun ω => (∑ j ∈ Finset.range m, d j ω)^2 +
        2 * (∑ j ∈ Finset.range m, d j ω * d m ω)) P := ih.1.add (hc.const_mul _)
    rw [integral_add ha hsq,integral_add ih.1 (hc.const_mul 2),integral_const_mul,
      integral_finsetSum _ (fun j _ => hi j m),Finset.sum_eq_zero
        (fun j hj => ho j m (Finset.mem_range.mp hj)),mul_zero,add_zero,ih.2,
      Finset.sum_range_succ]

end FlagAreas.Planar
