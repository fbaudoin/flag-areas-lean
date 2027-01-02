module

public import FlagAreas.Variation.Lebesgue


/-! Null sets of area increments jointly with radial observations. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry ProbabilityTheory
open scoped NNReal Matrix.Norms.Operator MatrixOrder

@[expose] public noncomputable section

namespace FlagAreas.Variation

variable {n d : ℕ}

open Gaussian Area

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} [IsProbabilityMeasure P]
    {E F : Type*} [mE : MeasurableSpace E] [MeasurableSpace F]

theorem joint_equiv {R : Ω → E} {Z : Ω → Blocks n d} (hr : Measurable R)
    (hz : Measurable Z) (h : ∀ᵐ ω ∂P, Equivalent (condDistrib Z R P (R ω)) volume) :
    Equivalent (P.map (fun ω => (R ω,Z ω))) ((P.map R).prod volume) := by
  let K := condDistrib Z R P
  rw [← compProd_map_condDistrib hr.aemeasurable hz.aemeasurable]
  have H (s : Set (E × Blocks n d)) (hs : MeasurableSet s) :
      ((P.map R) ⊗ₘ K) s = 0 ↔ ((P.map R).prod volume) s = 0 := by
    have hk : Measurable (fun x => K x (Prod.mk x ⁻¹' s)) :=
      Kernel.measurable_kernel_prodMk_left hs
    have hv : Measurable (fun x => volume (Prod.mk x ⁻¹' s)) :=
      measurable_measure_prodMk_left hs
    rw [Measure.compProd_apply hs,Measure.prod_apply hs,lintegral_map hk hr,
      lintegral_map hv hr]
    erw [lintegral_eq_zero_iff (hk.comp hr),lintegral_eq_zero_iff (hv.comp hr)]
    exact ⟨fun h₁ => (h.and h₁).mono fun _ hw => hw.1.2 hw.2,
      fun h₁ => (h.and h₁).mono fun _ hw => hw.1.1 hw.2⟩
  exact ⟨.mk fun s hs => (H s hs).mpr,.mk fun s hs => (H s hs).mp⟩

omit [IsProbabilityMeasure P] in
theorem Equivalent.project {R : Ω → E} {Z : Ω → Blocks n d} (hr : Measurable R)
    (hz : Measurable Z) (h : Equivalent (P.map (fun ω => (R ω,Z ω))) ((P.map R).prod volume))
    {f : E → F} (hf : Measurable f) :
    Equivalent (P.map (fun ω => (f (R ω),Z ω))) ((P.map (f ∘ R)).prod volume) := by
  have H := hf.prodMap (measurable_id (α := Blocks n d))
  have he := Measure.map_prod_map (P.map R) (volume : Measure (Blocks n d)) hf measurable_id
  rw [Measure.map_id,Measure.map_map hf hr] at he
  rw [he,show (fun ω => (f (R ω),Z ω)) = (Prod.map f id) ∘ (fun ω => (R ω,Z ω)) from rfl,
    ← Measure.map_map H (hr.prodMk hz)]
  exact ⟨h.1.map H,h.2.map H⟩


variable {X : ℝ → Ω → FullFlag n} {r : Fin n} {A : ℝ → Ω → State n} {τ : ℕ → ℝ≥0}

theorem conditional_equiv (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ ω ∂P, ContinuousOn (fun t => A t ω) (Ici 0))
    (hm : ∀ t : ℝ≥0, Measurable (A t)) (hτ : StrictMono τ) (d : ℕ) :
    ∀ᵐ ω ∂P, Equivalent (wholeKernel P (flagWeights X r) A τ d ω) volume := by
  filter_upwards [flag_whole hn p hi s c hm (d := d) hτ.monotone,
    flag_definite hn p hi] with ω hw hd
  apply blocks_equiv hw
  · intro k i j
    simp only [blockCov,Pi.sub_apply]
    rw [covariance_symm (B := 0) (fun _ _ => rfl) _ _ _ i j,
      covariance_symm (B := 0) (fun _ _ => rfl) _ (τ k.val) _ i j]
  exact fun k => hd _ _ (τ k.val).coe_nonneg (hτ (Nat.lt_succ_self _))

open scoped FlagAreas.Normal

theorem flag_joint (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ ω ∂P, ContinuousOn (fun t => A t ω) (Ici 0))
    (hm : ∀ t : ℝ≥0, Measurable (A t)) (hτ : StrictMono τ) (d : ℕ)
    {f : Ω → E} (hf : Measurable[allHistory (flagWeights X r)] f) :
    Equivalent (P.map (fun ω => (f ω,increments A τ d ω))) ((P.map f).prod volume) := by
  have hr : @Measurable Ω Ω m (allHistory (flagWeights X r)) id := by
    have hz : Patching.Observed ℱ (flagWeights X r) := by
      intro t ht
      rw [Real.toNNReal_of_nonneg ht]
      exact (Normal.pivot_cont r).measurable.comp (p.adapted ⟨t,ht⟩)
    exact fun _ h => all_le hz _ h
  have ha : Measurable (increments A τ d) :=
    Measurable.of_eval fun i => (hm (τ (i.val+1))).sub (hm (τ i.val))
  have H := joint_equiv (mE := allHistory (flagWeights X r)) hr ha
    (conditional_equiv hn p hi s c hm hτ d)
  exact Equivalent.project (mE := allHistory (flagWeights X r)) hr ha H hf


theorem increments_equiv (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ ω ∂P, ContinuousOn (fun t => A t ω) (Ici 0))
    (hm : ∀ t : ℝ≥0, Measurable (A t)) (hτ : StrictMono τ) (d : ℕ) :
    Equivalent (P.map (increments A τ d)) volume := by
  let f : Ω → ℝ := fun _ => 0
  have H := flag_joint hn p hi s c hm hτ d (f := f) measurable_const
  have ha : Measurable (increments A τ d) :=
    Measurable.of_eval fun i => (hm (τ (i.val+1))).sub (hm (τ i.val))
  have hf : Measurable f := measurable_const
  have he := And.intro (H.1.map measurable_snd) (H.2.map measurable_snd)
  rw [Measure.map_map measurable_snd (hf.prodMk ha),Measure.map_snd_prod,
    Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,measure_univ,one_smul] at he
  exact he

end FlagAreas.Variation
