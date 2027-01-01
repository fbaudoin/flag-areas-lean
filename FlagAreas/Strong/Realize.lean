module

public import FlagAreas.Strong.Input
public import FlagAreas.PathArea.Regular

/-! Transporting continuous nonanticipating solutions to matching input laws. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Strong

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {B : Noise n Ω}
    {s t : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P]
    {c : Rates n}

open ProbabilityTheory

variable {a d R T : ℝ} {V : ℝ → Ω → Frame n}

open scoped FlagAreas.Normal

variable {Γ : Type*} [m' : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 m'} {Y : Noise n Γ} {W : Γ → Frame n}
    {f : ℝ → Input n → Frame n}


open Construction.Dyadic (sample_bounds)


scoped instance frameComplete (n : ℕ) : CompleteSpace (Frame n) := by
  have hc : CompactSpace (Frame n) := inferInstance
  have H (E : Type) [MetricSpace E] [CompactSpace E] : CompleteSpace E := inferInstance
  exact @H (Frame n) inferInstance hc

def raw (f : ℝ → Input n → Frame n) (s : ℝ) (z : Input n) :=
  f s (cut s.toNNReal z)

def run (f : ℝ → Input n → Frame n) (s : ℝ) (z : Input n) :=
  Construction.Dyadic.version (fun r => raw f r z) (max s 0)

def motion (f : ℝ → Input n → Frame n) (W : Γ → Frame n) (Y : Noise n Γ)
    (s : ℝ) (x : Γ) := run f s (input W Y x)

theorem run_meas (hf : ∀ t, Measurable (f t)) (s : ℝ) : Measurable (run f s) :=
  @PathArea.measurable_version (Frame n) _ (frameComplete n) _ _ _ (Normal.frameMeasurable n) (Normal.frameBorel n) (Normal.frameCountable n) (raw f) (fun t _ => (hf t).comp (cut_meas _))
    _ (le_max_right _ _)

theorem run_cut (f : ℝ → Input n → Frame n) (hs : 0 ≤ s) (z : Input n) :
    run f s (cut s.toNNReal z) = run f s z := by
  unfold run Construction.Dyadic.version
  rw [max_eq_left hs]
  congr 1
  funext k
  dsimp only [raw]
  rw [cut_cut (Real.toNNReal_mono (sample_bounds k hs).1.2)]

def Reads (P : Measure Ω) (U : ℝ → Ω → Frame n) (B : Noise n Ω)
    (f : ℝ → Input n → Frame n) :=
  ∀ᵐ x ∂P, ∀ t, 0 ≤ t → U t x = evaluate f (U 0) B t x

omit [IsProbabilityMeasure P] in
theorem Reads.eq (e : Reads P U B f) (p : ContinuousFrame P ℱ U) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → U t x = motion f (U 0) B t x := by
  filter_upwards [e,p.paths] with x hx hc t ht
  unfold motion run
  rw [max_eq_left ht]
  exact (PathArea.version_eq hc (fun i j => (hx _ (by unfold Construction.Dyadic.point; positivity)).symm) ht).symm

def Matching (P : Measure Ω) (U : ℝ → Ω → Frame n) (B : Noise n Ω)
    (Q : Measure Γ) (W : Γ → Frame n) (Y : Noise n Γ) :=
  Q.map (input W Y) = P.map (input (U 0) B)

omit [IsProbabilityMeasure P] in
theorem start_meas (p : ContinuousFrame P ℱ U) : Measurable[ℱ 0] (U 0) := by
  have H := (frame_observed p 0 le_rfl).measurable
  rw [Real.toNNReal_zero] at H
  exact H

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem continuous (p : ContinuousFrame P ℱ U) (b : Brownian P ℱ B c)
    (hf : ∀ s, Measurable (f s)) (e : Reads P U B f)
    (hw : Measurable[𝒢 0] W) (y : Brownian Q 𝒢 Y c) (h : Matching P U B Q W Y) :
    ContinuousFrame Q 𝒢 (motion f W Y) := by
  constructor
  · intro t i j
    have H := (run_meas hf t).comp (cut_input hw y t)
    have E : run f t ∘ cut t ∘ input W Y = motion f W Y t := by
      funext x
      simpa only [Function.comp_apply,motion,Real.toNNReal_coe] using run_cut f t.coe_nonneg (input W Y x)
    rw [Function.comp_def (run f t) _] at H
    change Measurable[𝒢 t] (run f t ∘ cut t ∘ input W Y) at H
    rw [E] at H
    let _ := 𝒢 t
    exact (continuous_subtypeVal.matrix_elem i j).measurable.comp H
  · intro s _ i j
    exact (continuous_subtypeVal.matrix_elem i j).measurable.comp
      ((run_meas hf s).comp (input_meas hw y))
  · have H : ∀ᵐ z ∂Q.map (input W Y), PathArea.Regular (fun s => raw f s z) := by
      rw [show Q.map _ = P.map _ from h,ae_map_iff (input_meas (start_meas p) b).aemeasurable
        (@PathArea.measurable_regular (Frame n) _ _ _ (Normal.frameMeasurable n) (Normal.frameBorel n) (Normal.frameCountable n) (raw f) fun t _ => (hf t).comp (cut_meas _))]
      filter_upwards [e,p.paths] with x hx hc
      exact PathArea.regular_of_continuous hc fun i j =>
        (hx _ (by unfold Construction.Dyadic.point; positivity)).symm
    filter_upwards [ae_of_ae_map (input_meas hw y).aemeasurable H] with x hx
    exact (@PathArea.Regular.continuous (Frame n) _ _ (frameComplete n) _ hx).congr fun t ht => by simp only [motion,run,max_eq_left (show 0 ≤ t from ht)]


omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem starts (p : ContinuousFrame P ℱ U) (b : Brownian P ℱ B c)
    (hf : ∀ s, Measurable (f s)) (e : Reads P U B f)
    (hw : Measurable[𝒢 0] W) (y : Brownian Q 𝒢 Y c) (h : Matching P U B Q W Y) :
    motion f W Y 0 =ᵐ[Q] W := by
  have H : ∀ᵐ z ∂Q.map (input W Y), run f 0 z = z.1 := by
    rw [show Q.map _ = P.map _ from h,ae_map_iff (input_meas (start_meas p) b).aemeasurable
      (measurableSet_eq_fun (run_meas hf 0) measurable_fst)]
    exact (e.eq p).mono fun _ hx => (hx 0 le_rfl).symm
  exact ae_of_ae_map (input_meas hw y).aemeasurable H

theorem transfer {S : Type*} [MeasurableSpace S] {X : Ω → S} {Z : Γ → S}
    (hx : Measurable X) (hz : Measurable Z) (h : Q.map Z = P.map X)
    {F : ℕ → S → ℝ} {G : S → ℝ} (hf : ∀ i, Measurable (F i)) (hg : Measurable G)
    (he : TendstoInMeasure P (fun i => F i ∘ X) atTop (G ∘ X)) :
    TendstoInMeasure Q (fun i => F i ∘ Z) atTop (G ∘ Z) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at he ⊢
  intro ε hε
  refine (he ε hε).congr fun i => ?_
  have hm : MeasurableSet {z | ε ≤ ‖F i z - G z‖} :=
    measurableSet_le measurable_const ((hf i).sub hg).norm
  have E := congrArg (fun μ : Measure S => μ {z | ε ≤ ‖F i z - G z‖}) h
  simp only [Measure.map_apply hz hm,Measure.map_apply hx hm] at E
  exact congrArg ENNReal.toReal E.symm

end FlagAreas.Strong
