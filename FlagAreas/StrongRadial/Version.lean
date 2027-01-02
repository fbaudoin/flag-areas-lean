module

public import FlagAreas.StrongRadial.Predict

/-! Recovery from the radial noises and the initial masses. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongRadial

open FlagAreas.Strong (Bound)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ 𝒢 : Filtration ℝ≥0 m} {X Y : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t T d R δ : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P] {c : Rates n}


theorem localized (p : Solution P ℱ X B c) (hδ : δ ∈ Ioc (0:ℝ) 1) (hg : 𝒢 ≤ ℱ)
    (hb : Upper 𝒢 B) (h0 : Measurable[𝒢 0] (X 0))
    (ht : 0 ≤ t) (k : Fin n) :
    ∃ Y, Measurable[𝒢 t.toNNReal] Y ∧ ∀ᵐ ω ∂P, ω ∈ safe X δ t → X t ω k = Y ω := by
  let d := 4 * budget c δ t + 1
  have hd : 0 < d := by have := budget_nonneg c δ ht;unfold d;positivity
  have g := p.guard δ
  have H (l : ℕ) : ∃ Y, Seen 𝒢 Y t ∧ Error P X Y (safe X δ) t d ((3/4)^l) := by
    induction l with
    | zero =>
      rw [pow_zero]
      have m0 (𝒜 : Filtration ℝ≥0 m) : Seen 𝒜 (fun _ _ => (0 : Coord n)) t := by
        intro s _
        let _ := 𝒜 s.toNNReal
        exact measurable_const
      exact ⟨_,m0 𝒢,initial p g hd.le (m0 ℱ) (by simp)⟩
    | succ l ih =>
      obtain ⟨Y,my,h⟩ := ih
      have K (s : ℝ) (hs : s ∈ Icc 0 t) (i : Fin n) :=
        predict p g hδ hg hb h0 (R := (3/4)^l) (by positivity) hd
          (by unfold d;linarith) my h i hs
      choose! F hm he using K
      refine ⟨fun s ω i => F s i ω,?_,?_⟩
      · intro s hs
        let _ := 𝒢 s.toNNReal
        exact Measurable.of_eval (hm s hs)
      intro i s hs
      rw [pow_succ]
      exact he s hs i
  choose Y my he using H
  have K := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  have L := K.mul_const (Real.exp (d*t))
  rw [zero_mul] at L
  exact local_version (Y := fun l ω => Y l t ω k)
    (fun l => (measurable_pi_apply k).comp (my l t ⟨ht,le_rfl⟩)) L
    (fun l => he l k t ⟨ht,le_rfl⟩)

theorem version (p : Solution P ℱ X B c) (hg : 𝒢 ≤ ℱ)
    (hb : Upper 𝒢 B) (h0 : Measurable[𝒢 0] (X 0)) (ht : 0 ≤ t) :
    ∃ Y, Measurable[𝒢 t.toNNReal] Y ∧ X t =ᵐ[P] Y := by
  choose Y hm he using fun l k => localized p (threshold_mem l) hg hb h0 ht k
  refine ⟨fun ω k => limsup (fun l => Y l k ω) atTop,?_,?_⟩
  · let _ := 𝒢 t.toNNReal
    exact Measurable.of_eval fun k => Measurable.limsup (f := fun l => Y l k) fun l => hm l k
  filter_upwards [p.eventually_safe ht,ae_all_iff.mpr fun l => ae_all_iff.mpr (he l)]
    with ω hω hw
  funext k
  have H : Tendsto (fun l => Y l k ω) atTop (𝓝 (X t ω k)) :=
    tendsto_const_nhds.congr' (hω.mono fun l hl => hw l k hl)
  exact H.limsup_eq.symm

end FlagAreas.StrongRadial
