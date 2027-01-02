module

public import FlagAreas.StrongRadial.Independence

/-! Transfer of continuous radial solutions by their stopped input law. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongRadial

open ProbabilityTheory
open SkewProduct (together)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t : ℝ} [IsProbabilityMeasure P] {c : Rates n}

variable {Γ : Type*} [m' : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 m'} {Y : Noise n Γ} {V : Γ → Coord n}
    {f : ℝ → Input n → Coord n}

open Construction.Dyadic (sample_bounds)


def raw (f : ℝ → Input n → Coord n) (s : ℝ) (z : Input n) :=
  f s (stop s.toNNReal z)

def clip (x : Coord n) : Coord n := fun i => min 1 (max 0 (x i))

theorem clip_cont : Continuous (clip (n := n)) :=
  continuous_pi fun i => continuous_const.min (continuous_const.max (continuous_apply i))

def run (f : ℝ → Input n → Coord n) (s : ℝ) (z : Input n) :=
  clip (Construction.Dyadic.version (fun r => raw f r z) (max s 0))

def motion (f : ℝ → Input n → Coord n) (V : Γ → Coord n) (Y : Noise n Γ)
    (s : ℝ) (x : Γ) := run f s (input V Y x)

theorem run_meas (hf : ∀ t, Measurable (f t)) (s : ℝ) : Measurable (run f s) :=
  clip_cont.measurable.comp (PathArea.measurable_version (X := raw f)
    (fun t _ => (hf t).comp (cut_meas _)) (le_max_right _ _))

theorem run_stop (f : ℝ → Input n → Coord n) (hs : 0 ≤ s) (z : Input n) :
    run f s (stop s.toNNReal z) = run f s z := by
  unfold run Construction.Dyadic.version
  rw [max_eq_left hs]
  congr 2
  funext k
  dsimp only [raw]
  rw [cut_stop (Real.toNNReal_mono (sample_bounds k hs).1.2)]

def Reads (P : Measure Ω) (X : ℝ → Ω → Coord n) (B : Noise n Ω)
    (f : ℝ → Input n → Coord n) :=
  ∀ᵐ x ∂P, ∀ t, 0 ≤ t → X t x = raw f t (input (X 0) B x)

omit [IsProbabilityMeasure P] in
theorem Reads.eq (e : Reads P X B f) (p : Solution P ℱ X B c) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → X t x = motion f (X 0) B t x := by
  filter_upwards [e,p.paths] with x hx hc t ht
  unfold motion run
  rw [max_eq_left ht,PathArea.version_eq hc.1
    (fun i j => (hx _ (by unfold Construction.Dyadic.point; positivity)).symm) ht]
  funext i
  exact (min_eq_right (p.box t ht x i).2).symm.trans
    (by rw [clip,max_eq_right (p.box t ht x i).1])

def Matching (P : Measure Ω) (X : ℝ → Ω → Coord n) (B : Noise n Ω)
    (Q : Measure Γ) (V : Γ → Coord n) (Y : Noise n Γ) :=
  Q.map (input V Y) = P.map (input (X 0) B)

theorem matching (p : Solution P ℱ X B c)
    (hv : Measurable[𝒢 0] V) (y : Brownian Q 𝒢 Y c)
    (init : Q.map V = P.map (X 0)) : Matching P X B Q V Y := by
  have H := data_law p.brownian y p.initial_meas hv init
  have me : Measurable (Strong.record B) := Measurable.of_eval fun s => Strong.read p.brownian s.coe_nonneg
  have mf : Measurable (Strong.record Y) := Measurable.of_eval fun s => Strong.read y s.coe_nonneg
  have eq := congrArg (Measure.map (fun z => (divide z).1)) H
  rw [Measure.map_map divide_meas.fst ((hv.mono (𝒢.le _) le_rfl).prodMk mf),
    Measure.map_map divide_meas.fst ((p.initial_meas.mono (ℱ.le _) le_rfl).prodMk me)] at eq
  exact eq


omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem regular (p : Solution P ℱ X B c) (hf : ∀ s, Measurable (f s)) (e : Reads P X B f)
    (hv : Measurable[𝒢 0] V) (y : Brownian Q 𝒢 Y c) (h : Matching P X B Q V Y) :
    ∀ᵐ x ∂Q, ContinuousOn (fun s => motion f V Y s x) (Ici 0) ∧
      ∀ s, 0 ≤ s → ∀ i, 0 < motion f V Y s x i := by
  have H : ∀ᵐ z ∂Q.map (input V Y), PathArea.Regular (fun s => raw f s z) := by
    rw [show Q.map _ = P.map _ from h,ae_map_iff (input_meas p.initial_meas p.brownian).aemeasurable
      (PathArea.measurable_regular (X := raw f) fun t _ => (hf t).comp (cut_meas _))]
    filter_upwards [e,p.paths] with x hx hc
    exact PathArea.regular_of_continuous hc.1 fun i j =>
      (hx _ (by unfold Construction.Dyadic.point; positivity)).symm
  have K (a : ℕ) : ∀ᵐ z ∂Q.map (input V Y), ∃ k, z ∈ safe (run f) (threshold k) a := by
    have hm : MeasurableSet {z | ∃ k, z ∈ safe (run f) (threshold k) a} := by
      simp only [safe,ofPred_exists,ofPred_forall]
      exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun i => measurableSet_le measurable_const
          ((measurable_pi_apply i).comp (run_meas hf _))
    rw [show Q.map _ = P.map _ from h,ae_map_iff (input_meas p.initial_meas p.brownian).aemeasurable hm]
    filter_upwards [e.eq p,p.eventually_safe (Nat.cast_nonneg a)] with x he ha
    obtain ⟨k,hk⟩ := ha.exists
    refine ⟨k,fun j i => ?_⟩
    have hi := hk j i
    rw [he _ (le_min (Nat.cast_nonneg a) (TopologicalSpace.denseSeq ℝ≥0 j).coe_nonneg)] at hi
    exact hi
  filter_upwards [ae_of_ae_map (input_meas hv y).aemeasurable H,
    ae_of_ae_map (input_meas hv y).aemeasurable (ae_all_iff.mpr K)] with x hx hs
  have hc : ContinuousOn (fun s => motion f V Y s x) (Ici 0) :=
    (clip_cont.comp_continuousOn hx.continuous).congr fun t ht => by
      simp only [motion,run,max_eq_left (show 0 ≤ t from ht),Function.comp_apply]
  refine ⟨hc,fun t ht i => ?_⟩
  obtain ⟨a,ha⟩ := exists_nat_ge t
  obtain ⟨k,hk⟩ := hs a
  exact (threshold_mem k).1.trans_le
    ((safe_iff hc (Nat.cast_nonneg a)).mp hk t ⟨ht,ha⟩ i)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem starts (p : Solution P ℱ X B c) (hf : ∀ s, Measurable (f s)) (e : Reads P X B f)
    (hv : Measurable[𝒢 0] V) (y : Brownian Q 𝒢 Y c) (h : Matching P X B Q V Y) :
    motion f V Y 0 =ᵐ[Q] V := by
  have H : ∀ᵐ z ∂Q.map (input V Y), run f 0 z = z.1 := by
    rw [show Q.map _ = P.map _ from h,ae_map_iff (input_meas p.initial_meas p.brownian).aemeasurable
      (measurableSet_eq_fun (run_meas hf 0) measurable_fst)]
    exact (e.eq p).mono fun _ hx => (hx 0 le_rfl).symm
  exact ae_of_ae_map (input_meas hv y).aemeasurable H

end FlagAreas.StrongRadial
