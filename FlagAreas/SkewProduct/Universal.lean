module

public import FlagAreas.SkewProduct.Representation
public import FlagAreas.Immersion.Identify
public import FlagAreas.Transport.Main
public import FlagAreas.Lamperti.Path

/-! Section 5 for prescribed realizations on arbitrary probability spaces. -/

open FlagAreas.Berger FlagAreas.Construction ProbabilityTheory
open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.SkewProduct

open Area

variable {n : ℕ} {r : Fin n} {z : Row n} {W : FullFlag n}
  {Ω Γ Δ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ] [l : MeasurableSpace Δ]
  {P : Measure Ω} {Q : Measure Γ} {R : Measure Δ}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
  {ℱ : Filtration ℝ≥0 m} {𝒢 : Filtration ℝ≥0 k} {ℋ : Filtration ℝ≥0 l}
  {X : ℝ → Ω → FullFlag n} {A : ℝ → Ω → State n}
  {Y : ℝ → Γ → Row n} {Z : ℝ → Δ → Row n}

/-- Continuous area versions agree simultaneously at all times with the winding
of any horizontal lift starting over the prescribed flag in the chart. -/
theorem lift_area (hn : 2 ≤ n) {V : Frame n} (hv : InChart V r)
    {U : ℝ → Ω → Frame n} (p : Transport.Lift P ℱ X (fun _ => V) U)
    (hc : ∀ᵐ x ∂P, ContinuousOn (fun s => A s x) (Ici 0))
    (hs : AllSums P r (flagCoordinates X r) A) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → A t x = wind (rowPath U r) t x := by
  have hu : ∀ᵐ x ∂P, U 0 x = V := p.start
  have h := p.matrix.nonexit (fun M => horizontal_data M r) hn hv p.frame.paths hu
  have ha : AllSums P r (flagCoordinates (projection U) r) A := by
    intro T ht M a j
    apply (hs T ht M a j).congr_left
    intro N
    filter_upwards [p.over] with x hx
    apply partitionSum_congr a M ht
    intro t ht'
    simp only [flagCoordinates,hx t ht'.1]
  have hb : AllSums P r (flagCoordinates (projection U) r) (wind (rowPath U r)) := by
    unfold projection
    rw [flagCoordinates_eq]
    exact fun t ht M b j => horizontal_partition_area b hn hv p.frame hu p.matrix t ht M j
  exact Immersion.indistinguishable ha.left hb.left hc
    ((p.frame.lift h).paths.mono fun _ hx => hx.2)

/-- Nonvanishing holds simultaneously for all times. Transfer the event on
continuous paths, since the raw cylinder σ-algebra need not see that event. -/
theorem sphere_nonexit (hn : 2 ≤ n) {b : ℝ} (p : Diffusion b Q 𝒢 Y)
    (hi : ∀ᵐ y ∂Q, Y 0 y = z) (hne : ∀ j, z j ≠ 0) :
    ∀ᵐ y ∂Q, ∀ t, 0 ≤ t → ∀ j, Y t y j ≠ 0 := by
  obtain ⟨y,hy,hp⟩ := (hi.and p.paths).exists
  have hz : OnSphere z := hy ▸ hp.2 0 le_rfl
  obtain ⟨S,𝒮,T,q,hq,_⟩ := sphere_diffusion hn b z hz hne
  have he := q.law p (by
    rw [Measure.map_congr (show T 0 =ᵐ[(S : Measure _)] fun _ => z from hq.mono fun _ h => h.1),
      Measure.map_congr (show Y 0 =ᵐ[Q] fun _ => z from hi)]
    simp)
  obtain ⟨E,hE,hread⟩ := Lamperti.Brownian.read_set (Lamperti.Brownian.safe_meas (n := n))
  have hs : ∀ᵐ f ∂(S : Measure _).map (tracePath T), E.Mem f := by
    rw [ae_map_iff q.toMoments.trace_meas.aemeasurable hE]
    filter_upwards [q.paths,hq] with x hx h
    let γ : Lamperti.Brownian.Path n := ⟨tracePath T x,
      hx.1.comp_continuous NNReal.continuous_coe fun t => t.val_nonneg⟩
    change γ ∈ Lamperti.Brownian.read ⁻¹' E
    rw [hread]
    exact fun t j => (h.2.2 t t.val_nonneg j).1
  rw [he,ae_map_iff p.toMoments.trace_meas.aemeasurable hE] at hs
  filter_upwards [p.paths,hs] with x hx h t ht j
  let γ : Lamperti.Brownian.Path n := ⟨tracePath Y x,
    hx.1.comp_continuous NNReal.continuous_coe fun s => s.val_nonneg⟩
  change γ ∈ Lamperti.Brownian.read ⁻¹' E at h
  rw [hread] at h
  change Lamperti.Brownian.safe γ at h
  have H : Y t.toNNReal x j ≠ 0 := h t.toNNReal j
  rwa [Real.coe_toNNReal _ ht] at H

/-- The three process laws with the paper's matching initial masses. The
independent Brownian motions are sampled on product spaces. -/
theorem universal (hn : 2 ≤ n) (hne : ∀ j, z j ≠ 0) (hw : W.weights r = masses z)
    (p : Normal.Diffusion P ℱ X) (hi : ∀ᵐ x ∂P, X 0 x = W)
    (hc : ∀ᵐ x ∂P, ContinuousOn (fun s => A s x) (Ici 0))
    (hs : AllSums P r (flagCoordinates X r) A)
    (q : Diffusion (Real.sqrt 2) Q 𝒢 Y) (hj : ∀ᵐ y ∂Q, Y 0 y = z)
    (d : Diffusion 1 R ℋ Z) (hk : ∀ᵐ y ∂R, Z 0 y = z)
    {B : ℝ≥0 → Noise → ℝ} (h : IsBrownianReal B wiener) (hm : ∀ t, Measurable (B t)) :
    (P.prod (copies n wiener)).map (areaTrace r X A B) = Q.map (polarTrace Y) ∧
    Q.map (polarTrace Y) = (R.prod wiener).map (commonTrace Z B 1) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨V,rfl,hv⟩ := match_frame hne hw
  have hv' : InChart V r := by intro j; rw [hv]; exact hne j
  obtain ⟨U,u⟩ := Transport.exists_lift p (W := fun _ => V) measurable_const (hi.mono fun _ hx => hx.symm)
  obtain ⟨S,T,a,ht,b⟩ := matrix_solution V direction_skew
  have f := unitary_diffusion a b r
  have h0 : ∀ᵐ y ∂(S : Measure _), rowPath T r 0 y = z :=
    ht.mono fun y hy => by rw [rowPath,hy,hv]
  constructor
  · refine Eq.trans (Measure.map_congr ?_) ((flag_rotation hn hv' u.frame u.matrix a b
      u.start ht h hm).trans (polar_law f.toMoments.trace_meas q.toMoments.trace_meas
        (f.law q ?_)))
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae u.over,
        Measure.quasiMeasurePreserving_fst.ae (lift_area hn hv' u hc hs)] with x hx ha
      funext t
      simp only [areaTrace,hx t t.2,ha t t.2]
    · rw [Measure.map_congr (show rowPath T r 0 =ᵐ[(S : Measure _)] fun _ => z from h0),
        Measure.map_congr (show Y 0 =ᵐ[Q] fun _ => z from hj)]
      simp
  · symm
    apply common_law d q h hm _ _ (sphere_nonexit hn d hk hne)
    · rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    · rw [Measure.map_congr (show Z 0 =ᵐ[R] fun _ => z from hk),
        Measure.map_congr (show Y 0 =ᵐ[Q] fun _ => z from hj)]
      simp

end FlagAreas.SkewProduct
