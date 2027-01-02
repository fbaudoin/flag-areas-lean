module

public import FlagAreas.Manuscript.Density

/-! Conditional characteristic function given the entire radial history through T. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Gaussian
open FlagAreas.Berger FlagAreas.Immersion
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Manuscript

variable {Ω Γ E D : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    [MeasurableSpace E] [MeasurableSpace D] {P : Measure Ω} {Q : Measure Γ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem history_transfer {X : Ω → E} {Y : Γ → E} (hx : Measurable X)
    (hy : Measurable Y) (e : P.map X = Q.map Y) {R : E → D} (hr : Measurable R)
    {f g : E → ℂ} (hf : Measurable f) (hg : Measurable[MeasurableSpace.comap R inferInstance] g)
    (hi : Integrable (f ∘ Y) Q)
    (h : Q[f ∘ Y | MeasurableSpace.comap (R ∘ Y) inferInstance] =ᵐ[Q] g ∘ Y) :
    P[f ∘ X | MeasurableSpace.comap (R ∘ X) inferInstance] =ᵐ[P] g ∘ X := by
  have gm := hg.mono hr.comap_le le_rfl
  have transfer (v : E → ℂ) (hv : Measurable v) (i : Integrable (v ∘ Y) Q) :
      Integrable (v ∘ X) P := by
    rw [← integrable_map_measure hv.aestronglyMeasurable hx.aemeasurable,e,
      integrable_map_measure hv.aestronglyMeasurable hy.aemeasurable]
    exact i
  have ig := transfer g gm (integrable_condExp.congr h)
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (hr.comp hx).comap_le (transfer f hf hi)
    (fun _ _ _ => ig.integrableOn)
  · rintro _ ⟨S,hs,rfl⟩ _
    have H (v : E → ℂ) (hv : Measurable v) :
        ∫ x in (R ∘ X) ⁻¹' S, (v ∘ X) x ∂P = ∫ y in (R ∘ Y) ⁻¹' S, (v ∘ Y) y ∂Q := by
      exact (setIntegral_map (hr hs) hv.aestronglyMeasurable hx.aemeasurable).symm.trans
        ((congrArg (fun μ => ∫ z in R ⁻¹' S, v z ∂μ) e).trans
          (setIntegral_map (hr hs) hv.aestronglyMeasurable hy.aemeasurable))
    rw [H g gm,H f hf]
    exact (setIntegral_congr_ae (hr.comp hy hs) (h.symm.mono fun _ eq _ => eq)).trans
      (setIntegral_condExp (hr.comp hy).comap_le hi ⟨S,hs,rfl⟩)
  · rw [← MeasurableSpace.comap_comp]
    exact (hg.comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

variable {n : ℕ} {b : ℝ} {ℱ : Filtration ℝ≥0 m} {Z : ℝ → Ω → Row n}

abbrev PolarTrace (n : ℕ) := ℝ≥0 → Coord n × State n

def readMass (s : ℝ) (w : PolarTrace n) := (w s.toNNReal).1

omit m in
theorem read_history (Z : ℝ → Ω → Row n) (T : ℝ≥0) :
    Gaussian.history (massPath Z) T =
      MeasurableSpace.comap (Immersion.record readMass T ∘ polarTrace Z) inferInstance := by
  rw [history_eq]
  have e : Immersion.record readMass T ∘ polarTrace Z = Immersion.record (massPath Z) T := by
    funext ω s
    simp [Immersion.record,readMass,polarTrace]
  rw [e]

def damping (b : ℝ) (u : Coord n) (T : ℝ≥0) :=
  discount (cost (berger b) u readMass) T

omit m in
theorem damping_eq (u : Coord n) (T : ℝ≥0) (ω : Ω)
    (hc : ContinuousOn (fun s => cost (berger b) u (massPath Z) s ω) (Ici 0)) :
    damping b u T (polarTrace Z ω) =
      ↑(Real.exp (-(∫ s in (0:ℝ)..T, cost (berger b) u (massPath Z) s ω))) := by
  have he : EqOn (fun s => cost (berger b) u readMass s (polarTrace Z ω))
      (fun s => cost (berger b) u (massPath Z) s ω) (Ici 0) := by
    intro s hs
    simp only [cost,readMass,polarTrace,Real.coe_toNNReal _ (mem_Ici.mp hs)]
  unfold damping
  rw [discount_eq (hc.congr he) T.coe_nonneg]
  congr 3
  exact intervalIntegral.integral_congr (he.mono (Gaussian.cut le_rfl T.coe_nonneg))

theorem radial_transform (hn : 2 ≤ n) {z : Row n} (hz : OnSphere z)
    (hne : ∀ i, z i ≠ 0) (p : Berger.Diffusion b P ℱ Z) (hi : ∀ᵐ ω ∂P, Z 0 ω = z)
    (T : ℝ≥0) (u : Coord n) :
    P[fun ω => Endpoint.phase u (wind Z T ω) | Gaussian.history (massPath Z) T] =ᵐ[P]
      fun ω => ↑(Real.exp (-(∫ s in (0:ℝ)..T,
        ((∑ i, u i ^ 2 / massPath Z s ω i) + (b^2-1) * (∑ i, u i)^2) / 2))) := by
  let r : Fin n := ⟨0,by omega⟩
  obtain ⟨V,hV⟩ := Berger.completion r hz
  have hv : InChart V r := by rw [InChart,hV]; exact hne
  have : NeZero n := ⟨by omega⟩
  obtain ⟨Q,U,q,hq⟩ := Berger.solution b V
  let W := rowPath U r
  have a := p.toMoments.trace_meas
  have d := (q.diffusion r).toMoments.trace_meas
  have h₀ : W 0 =ᵐ[(Q : Measure _)] fun _ => z := hq.mono fun _ hw => by
    rw [show W = rowPath U r from rfl,rowPath,hw,hV]
  have e := polar_law a d (p.law (q.diffusion r) (by
    rw [Measure.map_congr (show Z 0 =ᵐ[P] fun _ => z from hi),Measure.map_congr h₀]
    simp))
  have ma : Measurable (polarTrace Z) := by rw [polar_eq]; exact polarRead_meas.comp a
  have md : Measurable (polarTrace W) := by rw [polar_eq]; exact polarRead_meas.comp d
  let R := Immersion.record (readMass (n := n)) T
  have mr : Measurable R := Measurable.of_eval fun s => (measurable_pi_apply _).fst
  let f := fun w : PolarTrace n => Endpoint.phase u (w T).2
  have mf : Measurable f := Winding.phase_meas (measurable_pi_apply T).snd (WithLp.toLp 2 u)
  have mg : Measurable[MeasurableSpace.comap R inferInstance] (damping b u T) := by
    rw [show MeasurableSpace.comap R _ = _ from (history_eq readMass T).symm]
    exact discount_past _ _ _ _
  have i : Integrable (f ∘ polarTrace W) (Q : Measure _) :=
    Winding.phase_int ((measurable_pi_apply T).comp md).snd (WithLp.toLp 2 u)
  have H : (Q : Measure _)[f ∘ polarTrace W | MeasurableSpace.comap (R ∘ polarTrace W)
      inferInstance] =ᵐ[(Q : Measure _)] damping b u T ∘ polarTrace W := by
    rw [← read_history W T]
    refine ((q.charts hn hv hq).formula T u).trans ?_
    have h := q.interior hn hv hq
    filter_upwards [cost_cont h (berger b) u,integrated h (berger b) u T.coe_nonneg]
      with ω hc hw
    symm
    exact (damping_eq u T ω hc).trans (by rw [hw])
  rw [read_history]
  refine (history_transfer ma md e mr mf mg i H).trans ?_
  filter_upwards [p.paths,SkewProduct.sphere_nonexit hn p hi hne] with ω hp hw
  have hx (s : ℝ) (hs : 0 ≤ s) : Dirichlet.inside (massPath Z s ω) :=
    ⟨fun j => pow_pos (norm_pos_iff.mpr (hw s hs j)) _,hp.2 s hs⟩
  have hc : ContinuousOn (fun s => massPath Z s ω) (Ici 0) :=
    (show Continuous (masses (n := n)) by unfold masses; fun_prop).comp_continuousOn hp.1
  have h : ContinuousOn (fun s => cost (berger b) u (massPath Z) s ω) (Ici 0) :=
    fun s hs => (potential_cont _ _ (hx s hs).1).comp_continuousWithinAt
      (f := fun s => massPath Z s ω) (hc s hs)
  rw [Function.comp_apply,damping_eq u T ω h]
  congr 3
  exact intervalIntegral.integral_congr fun s hs =>
    Berger.potential_eq b u (hx s (Gaussian.cut le_rfl T.coe_nonneg hs))

open BergerMetric (ambientPath position)

/-- Lines 1206–1211. The conditional transform at any frequency, given
the whole history of the masses up to the observation time. -/
theorem sphere_history {Y : ℝ → Ω → Surface.Sphere (n+1)} {z : Surface.Sphere (n+1)}
    {η : ℝ → Ω → State (n+1)} (hn : 0 < n) (hb : 0 < b)
    (hne : ∀ i, position z i ≠ 0) (p : SphereBM b hb.ne' P ℱ Y)
    (hi : ∀ᵐ ω ∂P, Y 0 ω = z) (e : Arguments P (ambientPath Y) η)
    (T : ℝ≥0) (u : Coord (n+1)) :
    let L := massPath (ambientPath Y)
    P[fun ω => Complex.exp (↑(∑ j, (η T ω j - η 0 ω j) * u j) * Complex.I)
      | Gaussian.history L T] =ᵐ[P]
      fun ω => ↑(Real.exp (-(∫ s in (0:ℝ)..T,
        ((∑ i, u i ^ 2 / L s ω i) + (b^2-1) * (∑ i, u i)^2) / 2))) := by
  have H := start_position hi
  refine (condExp_congr_ae ?_).trans
    (radial_transform (by omega) (BergerMetric.sphere z) hne p.ambient H T u)
  filter_upwards [e.increments (by omega) p.ambient H hne] with ω hw
  simp only [Endpoint.phase,hw T T.coe_nonneg,PiLp.sub_apply]

end FlagAreas.Manuscript
