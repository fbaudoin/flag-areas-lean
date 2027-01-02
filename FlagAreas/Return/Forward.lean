module

public import FlagAreas.Return.Dual

/-! Conditional forward paths as matrix increments from a measurable sphere section. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Return

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge Spectral
open scoped FlagAreas.Normal
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}


variable {A : Set (Pinned.Path n)} {E : Set (ℝ≥0 → Row n)} {D : Set (Row n)}
    [IsProbabilityMeasure R]
open Doob (Past history observed)


open Spherical (run sectionFrame shift)

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 k} {U : ℝ → Γ → Frame n}

def clip (a : ℝ≥0) (x : ℝ≥0 → Row n) (i : ℝ≥0) := x (min a i)

theorem clip_meas (a : ℝ≥0) : Measurable (clip (n := n) a) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

omit [IsProbabilityMeasure R] in
theorem future (p : Source b z R) (q : Spherical.Driver b Q 𝒢 U)
    (r : Fin n) (a : ℝ≥0) :
    R.map (forward a) =
      ((R.map (position a)).prod Q).map (clip a ∘ Function.uncurry (run r U)) := by
  obtain ⟨P,ℱ,Z,G,h,hm,he,hg⟩ := p.diffusion
  have H := q.future r h a (A := univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at H
  have hh : R.map (position a) = (P : Measure _).map (Z a) := by
    rw [← he,Measure.map_map (Doob.pos_meas a) hm]
    exact Measure.map_congr (hg.mono fun _ hw => congrArg Prod.fst (hw.2 a a.val_nonneg))
  rw [hh,← Measure.map_map (clip_meas a) (q.run_meas r),← H,
    Measure.map_map (clip_meas a) (Spherical.restart h a).toMoments.trace_meas,
    ← he,Measure.map_map (forward_meas _) hm]
  apply Measure.map_congr
  filter_upwards [hg] with ω hw
  funext i
  exact congrArg Prod.fst (hw.2 (a + (min a i : ℝ≥0) : ℝ)
    (add_nonneg a.val_nonneg (min a i).val_nonneg))

open TopologicalSpace
def fast (δ : ℝ≥0) (ε : ℝ) : Set (ℝ≥0 → Row n) :=
  {x | ∃ j : ℕ, ε < dist (x (min δ (denseSeq ℝ≥0 j))) (x 0)}

theorem fast_meas (δ : ℝ≥0) (ε : ℝ) : MeasurableSet (fast (n := n) δ ε) := by
  unfold fast
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const
    ((measurable_pi_apply _).dist (measurable_pi_apply _))

theorem slow {δ : ℝ≥0} {ε : ℝ} {x : ℝ≥0 → Row n} (hx : Continuous x)
    (h : x ∉ fast δ ε) (i : ℝ≥0) (hi : i ≤ δ) : dist (x i) (x 0) ≤ ε := by
  have hc : Continuous (fun j => dist (x (min δ j)) (x 0)) :=
    (hx.comp (continuous_const.min continuous_id)).dist continuous_const
  have H : ∀ j, dist (x (min δ j)) (x 0) ≤ ε := by
    intro j
    by_contra! h'
    obtain ⟨k,hk⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open
      (s := {u | ε < dist (x (min δ u)) (x 0)}) (isOpen_lt continuous_const hc) ⟨j,h'⟩
    exact h ⟨k,hk⟩
  simpa only [min_eq_right hi] using H i


def shortTime (k : ℕ) : ℝ≥0 := (k+1 : ℝ≥0)⁻¹

theorem short_limit : Tendsto shortTime atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (fun k : ℕ => le_add_of_nonneg_right (show (0:ℝ≥0) ≤ 1 by simp))
      tendsto_natCast_atTop_atTop)

def jump (U : ℝ → Γ → Frame n) (δ : ℝ≥0) (W : Set (Frame n)) :=
  {ω | ∃ j : ℕ, U (min δ (denseSeq ℝ≥0 j) : ℝ≥0) ω ∉ W}

theorem small_jump (q : Spherical.Driver b Q 𝒢 U) {W : Set (Frame n)}
    (hw : IsOpen W) (h1 : 1 ∈ W) :
    Tendsto (fun k => Q.real (jump U (shortTime k) W)) atTop (𝓝 0) := by
  apply Area.rare
  · intro k
    unfold jump
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun j =>
      (q.meas (min (shortTime k) (denseSeq ℝ≥0 j)).val_nonneg hw.measurableSet).compl
  filter_upwards [q.init] with ω hω
  have hc : Continuous (fun t : ℝ≥0 => U t ω) :=
    (q.paths ω).comp_continuous NNReal.continuous_coe (fun t => t.val_nonneg)
  obtain ⟨ε,he,H⟩ := Metric.mem_nhds_iff.mp
    ((hw.preimage hc).mem_nhds (x := 0) (by change U 0 ω ∈ W; rwa [hω]))
  filter_upwards [short_limit.eventually (Metric.ball_mem_nhds _ he)] with k hk
  rintro ⟨j,hj⟩
  apply hj
  apply H
  rw [Metric.mem_ball]
  simp only [NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg (NNReal.coe_nonneg _)] at hk ⊢
  exact lt_of_le_of_lt (by exact_mod_cast min_le_left (shortTime k) (denseSeq ℝ≥0 j)) hk

theorem quick_bound (p : Source b z R) (q : Spherical.Driver b Q 𝒢 U)
    (r : Fin n) (a : ℝ≥0) {ε : ℝ} (he : 0 < ε) :
    ∃ W : Set (Frame n), IsOpen W ∧ 1 ∈ W ∧ ∀ δ : ℝ≥0, δ ≤ a →
      ∀ D : Set (Row n), MeasurableSet D →
      R.real (forward a ⁻¹' ({x | x 0 ∈ D} ∩ fast δ ε)) ≤
        (R.map (position a)).real D * Q.real (jump U δ W) := by
  have hc : Continuous (fun x : Frame n × Frame n => Metric.column r (x.1 * x.2)) :=
    (Metric.column_cont r).comp (continuous_fst.mul continuous_snd)
  let O := {x : Frame n × Frame n | dist (Metric.column r (x.1 * x.2)) (Metric.column r x.1) < ε}
  have ho : IsOpen O := isOpen_lt (hc.dist ((Metric.column_cont r).comp continuous_fst)) continuous_const
  have hs : (univ : Set (Frame n)) ×ˢ {1} ⊆ O := by
    rintro ⟨V,U⟩ ⟨_,h⟩
    change U = 1 at h
    simpa [O,h] using he
  obtain ⟨S,W,_,hw,hu,h1,H⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton ho hs
  refine ⟨W,hw,h1 rfl,?_⟩
  intro δ hδ D hD
  have hm : MeasurableSet ({x | x 0 ∈ D} ∩ fast δ ε) :=
    (measurable_pi_apply (0:ℝ≥0) hD).inter (fast_meas δ ε)
  rw [← map_measureReal_apply_of_aemeasurable (forward_meas _).aemeasurable hm,future p q r a,
    map_measureReal_apply_of_aemeasurable ((clip_meas a).comp (q.run_meas r)).aemeasurable hm,← measureReal_prod_prod]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae q.init,
    Measure.quasiMeasurePreserving_fst.ae
      ((ae_map_iff (Doob.pos_meas a).aemeasurable Doob.regular_meas).mpr
        (Doob.regular_ae p a))] with x hx hx'
  rintro ⟨ha,j,hj⟩
  have hi : min δ (denseSeq ℝ≥0 j) ≤ a := (min_le_left _ _).trans hδ
  simp only [mem_ofPred_eq,Function.comp_apply,Function.uncurry_def,clip,min_eq_right hi,min_zero,
    run,NNReal.coe_zero,hx,mul_one,Spherical.section_spec r (z := x.1) hx'.2] at ha hj
  refine ⟨ha,j,fun h => ?_⟩
  have K := H (a := (sectionFrame r x.1,U (min δ (denseSeq ℝ≥0 j) : ℝ≥0) x.2))
    ⟨hu trivial,h⟩
  simp only [O,mem_ofPred_eq,Spherical.section_spec r (z := x.1) hx'.2] at K
  exact hj.not_ge K.le

end FlagAreas.Return
