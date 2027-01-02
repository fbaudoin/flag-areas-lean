module

public import FlagAreas.Patching.Unbounded

/-! Initial data need not be bounded. Subtract the initial value on
each path before localizing. On the enlarged chart the initial value
is a frozen coordinate, so its local truncation is a bounded martingale. -/

open Filter Topology MeasureTheory Set
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Patching

variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {F G : ℝ → Ω → ℂ}
    [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {X : ℝ → Ω → E}

def increment (F : ℝ → Ω → ℂ) (t : ℝ) (x : Ω) := F t x - F 0 x

theorem shift_test (h : LocalTest P ℱ F G) {Z : Ω → ℂ}
    (hm : Measurable[ℱ 0] Z) (hi : Integrable Z P) :
    LocalTest P ℱ (fun t x => F t x - Z x) G := by
  obtain ⟨τ,hτ,M,hM,e⟩ := h
  refine ⟨τ,hτ,_,fun k => (hM k).sub (martingale_const_fun ℱ P hm.stronglyMeasurable hi),?_⟩
  filter_upwards [e] with x hx k t
  change M k t x - Z x = _
  rw [hx,compensated,compensated,sub_right_comm]

theorem restore (h : LocalTest P ℱ (increment F) G)
    {Z : Ω → ℂ} (hm : Measurable[ℱ 0] Z) (hi : Integrable Z P) (he : F 0 =ᵐ[P] Z) :
    LocalTest P ℱ F G := by
  apply (shift_test h hm.neg hi.neg).congr
  filter_upwards [he] with x hx t _
  simp [increment,hx]

theorem restore_const (h : LocalTest P ℱ (increment F) G)
    {z : ℂ} (he : ∀ᵐ x ∂P, F 0 x = z) : LocalTest P ℱ F G :=
  restore h measurable_const (integrable_const z) he

omit [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] in
theorem LocalChart.increment {x : E} (h : LocalChart P ℱ X F G x)
    (hf : Measurable[ℱ 0] (F 0)) (z : ℂ) :
    LocalChart P ℱ (fun t w => (X t w,F 0 w)) (increment F) G (x,z) := by
  obtain ⟨δ,f,g,hd,p,hb,hg,hc,e⟩ := h
  let S := {w | ‖F 0 w‖ ≤ ‖z‖ + δ}
  let Z := S.indicator (F 0)
  have hz : Measurable[ℱ 0] Z := by
    let _ := ℱ 0
    exact hf.indicator (measurableSet_le hf.norm measurable_const)
  have bound (w : Ω) : ‖Z w‖ ≤ ‖z‖ + δ := by
    by_cases hw : w ∈ S
    · rw [show Z w = F 0 w from indicator_of_mem hw _]
      exact hw
    · simp only [Z,indicator_of_notMem hw,norm_zero]
      positivity
  have hi : Integrable Z P := (integrable_const (‖z‖+δ)).mono'
    (hz.mono (ℱ.le _) le_rfl).aestronglyMeasurable (ae_of_all _ bound)
  refine ⟨δ,_,g,hd,shift_test p hz hi,?_,hg,
    hc.mono fun _ hw => hw.sub continuousOn_const,?_⟩
  · intro T ht
    obtain ⟨C,hC,H⟩ := hb T ht
    refine ⟨C+(‖z‖+δ),by positivity,?_⟩
    filter_upwards [H] with w hw t ht'
    rw [compensated,sub_right_comm]
    exact (norm_sub_le _ _).trans (add_le_add (hw t ht') (bound w))
  filter_upwards [e] with w hw t ht hdist
  rw [Prod.dist_eq] at hdist
  obtain ⟨a,b⟩ := max_lt_iff.mp hdist
  have hs : w ∈ S := by
    change ‖F 0 w‖ ≤ ‖z‖ + δ
    have H := norm_sub_norm_le (F 0 w) z
    rw [dist_eq_norm] at b
    linarith
  obtain ⟨h₁,h₂⟩ := hw t ht a
  exact ⟨by rw [Patching.increment,h₁,show Z w = F 0 w from indicator_of_mem hs _],h₂⟩

theorem increment_test (hx : Observed ℱ X) (loc : ∀ x, LocalChart P ℱ X F G x)
    (hp : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Ici 0))
    (hf : Observed ℱ F) (hg : Observed ℱ G)
    (cf : ∀ᵐ ω ∂P, ContinuousOn (fun t => F t ω) (Ici 0))
    (cg : ∀ᵐ ω ∂P, ContinuousOn (fun t => G t ω) (Ici 0)) :
    LocalTest P ℱ (increment F) G := by
  have h0 : Measurable[ℱ 0] (F 0) := by
    have h := hf 0 le_rfl
    rw [Real.toNNReal_zero] at h
    exact h
  have he (t : ℝ) : Measurable[ℱ t.toNNReal] (F 0) :=
    h0.mono (ℱ.mono zero_le) le_rfl
  exact unbounded_test (fun t ht => (hx t ht).prodMk (he t))
    (fun z => (loc z.1).increment h0 z.2)
    (hp.mono fun _ h => h.prodMk continuousOn_const)
    (fun t ht => (hf t ht).sub (he t)) hg
    (cf.mono fun _ h => h.sub continuousOn_const) cg le_rfl (by simp [increment])

end FlagAreas.Patching
