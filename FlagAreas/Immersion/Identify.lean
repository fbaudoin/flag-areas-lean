module

public import FlagAreas.Immersion.Recovered

/-! Continuous area versions agree on all times and recover horizontal reference frames. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Immersion

open FlagAreas.Normal FlagAreas.Construction
open scoped ENNReal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 k}
    {Y : ℝ → Γ → FullFlag n} {V' : ℝ → Γ → Frame n}
    {s t : ℝ} {A : Set Ω} {B : Set Γ} {w : Ω → ℝ≥0∞}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open PathArea Symmetry

variable {a : Selection n}

open Area Construction.Dyadic

omit [IsProbabilityMeasure P] in
theorem indistinguishable {Z : ℝ → Ω → Mat n} {C D : ℝ → Ω → State n}
    (h : IsArea P r Z C) (h' : IsArea P r Z D)
    (hc : ∀ᵐ x ∂P, ContinuousOn (fun t => C t x) (Ici 0))
    (hd : ∀ᵐ x ∂P, ContinuousOn (fun t => D t x) (Ici 0)) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → C t x = D t x := by
  have H (k j : ℕ) := h.unique h' (t := point k j) (by unfold point; positivity)
  filter_upwards [hc,hd,ae_all_iff.mpr fun k => ae_all_iff.mpr (H k)] with x hx hy he t ht
  have hs : Tendsto (fun k => sample k t) atTop (𝓝[Ici 0] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨sample_limit ht,.of_forall fun k => (sample_bounds k ht).1.1⟩
  apply tendsto_nhds_unique ((hx t ht).tendsto.comp hs)
  exact ((hy t ht).tendsto.comp hs).congr fun k => (he k (idx k t)).symm

def Positive (r : Fin n) (V : Frame n) : Prop :=
  InChart V r ∧ ∀ j, Complex.arg (V r j) = 0

theorem frame_positive (hw : W ∈ Normal.interior r) : Positive r (frame r W) :=
  ⟨(frame_spec hw).1,(frame_spec hw).2.2.1⟩

theorem positive_meas (r : Fin n) : MeasurableSet {V : Frame n | Positive r V} := by
  change MeasurableSet ({V : Frame n | InChart V r} ∩ {V : Frame n | ∀ j, Complex.arg (V r j) = 0})
  apply (Mixture.chart_event r).inter
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_eq_fun
    (Complex.measurable_arg.comp (continuous_subtypeVal.matrix_elem r j).measurable) measurable_const

theorem recover_reference (p : ContinuousFrame P ℱ U)
    (hi : ∀ᵐ x ∂P, Positive r (U 0 x))
    (hn : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → InChart (U t x) r)
    (ha : Realizes (P.map (flagPath U)) r a)
    (hs : AllSums P r (flagCoordinates (projection U) r) (wind (rowPath U r))) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → recovered a r (projection U) t x = U t x := by
  obtain ⟨hc,he⟩ := ha.read p
  have H := indistinguishable he.left hs.left (hc.mono fun _ hx => hx.continuousOn)
    ((p.lift hn).paths.mono fun _ hx => hx.2)
  filter_upwards [H,p.paths,hi,hn] with x hx hp h0 hne t ht
  have hw : projection U t x ∈ Normal.interior r := by
    simp only [projection,Normal.interior,mem_ofPred_eq,flag_weights]
    exact weight_pos _ _ (hne t ht)
  apply Subtype.ext
  rw [recovered_eq a r _ ht,Affine.lift,max_eq_left ht]
  change (↑(frame r (projection U t x) * phase (area a r t (flagPath U x))) : Mat n) = _
  rw [(frame_spec hw).2.2.2,hx t ht,projection,flag_chart]
  apply SkewProduct.lift_eq (hne t ht)
  intro j
  have K := increment_phase (z := fun s => U s x r j)
    ((continuous_subtypeVal.matrix_elem r j).comp_continuousOn hp)
    (fun s hs => hne s hs j) ht
  rw [h0.2,zero_add] at K
  simpa only [wind,WithLp.ofLp_toLp,max_eq_left ht,rowPath] using K

end FlagAreas.Immersion
