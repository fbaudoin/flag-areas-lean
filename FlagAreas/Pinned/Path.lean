module

public import FlagAreas.Pinned.Join
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Continuous sphere paths with lifted arguments. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Pinned

open FlagAreas.Period ProbabilityTheory

variable {n : ℕ} {x y v : Coord n} {b t ε : ℝ}

open Geometry Loop Construction
open scoped NNReal Matrix.Norms.Operator

variable {z : Row n}

abbrev Path (n : ℕ) := C(ℝ, Row n × State n)

def endpoint (t : ℝ) (γ : Path n) : Lift n :=
  (masses (γ t).1,revolutions (γ t).2)

theorem endpoint_meas (t : ℝ) : Measurable (endpoint (n := n) t) := by
  have hm := ContinuousMap.measurable_eval (Y := Row n × State n) t
  exact ((show Continuous (masses (n := n)) by unfold masses;fun_prop).measurable.comp hm.fst).prodMk
    ((revolutions_cont n).measurable.comp hm.snd)

def valid (z : Row n) (p : Row n × State n) : Prop :=
  Berger.OnSphere p.1 ∧ ∀ j, (‖p.1 j‖ : ℂ) *
    Complex.exp (↑(Complex.arg (z j) + p.2 j) * Complex.I) = p.1 j

def regular (p : Row n × State n) : Prop := ∀ j, p.1 j ≠ 0

def Good (z : Row n) (γ : Path n) : Prop :=
  γ 0 = (z,0) ∧ (∀ s, valid z (γ s)) ∧ ∀ s, regular (γ s)

theorem valid_closed (z : Row n) : IsClosed {p | valid z p} := by
  simp only [valid,Berger.OnSphere,ofPred_and,ofPred_forall]
  refine (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_iInter fun j => isClosed_eq ?_ ?_) <;> fun_prop

theorem regular_open (n : ℕ) : IsOpen {p : Row n × State n | regular p} := by
  simp only [regular,ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_ne_fun (by fun_prop) continuous_const

theorem good_meas (z : Row n) : MeasurableSet {γ | Good z γ} := by
  have hc : IsClosed {γ : Path n | ∀ s, valid z (γ s)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => (valid_closed z).preimage (show Continuous (fun γ : Path n => γ s) by fun_prop)
  have he : {γ : Path n | ∀ s, regular (γ s)} =
      ⋂ d : ℕ, {γ : Path n | MapsTo γ (Icc (-(d:ℝ)) d) {p | regular p}} := by
    ext γ
    simp only [mem_iInter,mem_ofPred_eq]
    refine ⟨fun h _ s _ => h s, fun h s => ?_⟩
    obtain ⟨d,hd⟩ := exists_nat_gt |s|
    exact h d (abs_le.mp hd.le)
  unfold Good
  rw [ofPred_and,ofPred_and,he]
  refine (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const).inter
    (hc.measurableSet.inter (MeasurableSet.iInter fun d => ?_))
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc (regular_open n)).measurableSet

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {Z : ℝ → Ω → Row n}

theorem path_version (p : Berger.Diffusion b P ℱ Z)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun s => wind Z s ω) (Ici 0)) :
    ∃ G : Ω → Path n, Measurable G ∧ ∀ᵐ ω ∂P,
      ∀ s, G ω s = (Z (max s 0) ω, wind Z (max s 0) ω) := by
  let f (ω : Ω) (s : ℝ) := (Z (max s 0) ω, wind Z (max s 0) ω)
  have he : ∀ᵐ ω ∂P, Continuous (f ω) := by
    filter_upwards [p.paths,hc] with ω hw ha
    exact (hw.1.prodMk ha).comp_continuous (continuous_id.max continuous_const)
      fun s => le_max_right s 0
  obtain ⟨s,hs,hm,h₀⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  classical
  let G (ω : Ω) : Path n := if h : ω ∈ s then 0 else
    ⟨f ω,of_not_not fun h' => h (hs h')⟩
  refine ⟨G,ContinuousMap.measurable_iff_eval.mpr fun t => ?_,?_⟩
  · have hZ (r : ℝ) (hr : 0 ≤ r) : Measurable (Z r) :=
      (p.observed r hr).mono (ℱ.le _) le_rfl
    have hA : Measurable (wind Z (max t 0)) := wind_measurable _ fun r hr j =>
      (measurable_pi_apply j).comp (hZ r hr.1)
    have h : (fun ω => G ω t) = sᶜ.indicator (fun ω => f ω t) := by
      ext ω : 1
      by_cases hw : ω ∈ s <;> simp [G,hw]
    rw [h]
    exact ((hZ _ (le_max_right t 0)).prodMk hA).indicator hm.compl
  filter_upwards [show ∀ᵐ ω ∂P, ω ∉ s by simpa [ae_iff] using h₀] with ω hw t
  simp [G,hw,f]

/-- A law on the continuous path space obtained from an actual Berger diffusion. -/
structure Source (b : ℝ) (z : Row n) (R : Measure (Path n)) : Prop where
  diffusion : ∃ (P : ProbabilityMeasure (Sample n))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Sample n)))
    (Z : ℝ → Sample n → Row n) (G : Sample n → Path n),
    Berger.Diffusion b P ℱ Z ∧ Measurable G ∧ (P : Measure _).map G = R ∧
    ∀ᵐ ω ∂(P : Measure _), Z 0 ω = z ∧ ∀ s, 0 ≤ s → G ω s = (Z s ω, wind Z s ω)
  good : ∀ᵐ γ ∂R, Good z γ
  lifted : ∀ {μ : Measure (Coord n)}, Reference μ → ∀ t, 0 < t →
    R.map (endpoint t) = ((law 0 μ).prod volume).withDensity (density b t (masses z))

theorem source_exists (hn : 2 ≤ n) (hb : b ≠ 0) (hz : Berger.OnSphere z)
    (hne : ∀ j, z j ≠ 0) :
    ∃ R : ProbabilityMeasure (Path n), Source b z R := by
  obtain ⟨P,ℱ,Z,p,ha,_,H,_⟩ := Winding.sphere_density hn hb z hz hne
  obtain ⟨G,hm,hg⟩ := path_version p (ha.mono fun _ h => h.2.1)
  have he : ∀ᵐ ω ∂(P : Measure _), Z 0 ω = z ∧ ∀ s, 0 ≤ s → G ω s = (Z s ω, wind Z s ω) := by
    filter_upwards [hg,ha] with ω hw h
    exact ⟨h.1,fun s hs => by rw [hw,max_eq_left hs]⟩
  refine ⟨⟨(P : Measure _).map G,(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance⟩,
    ⟨P,ℱ,Z,G,p,hm,rfl,he⟩,?_,?_⟩
  · apply (ae_map_iff hm.aemeasurable (good_meas z)).mpr
    filter_upwards [ha,p.paths,hg] with ω hw hp h
    refine ⟨by simp [h,hw.1],fun s => ?_,fun s => ?_⟩
    · rw [h]
      exact ⟨hp.2 _ (le_max_right _ _),fun i => (hw.2.2 _ (le_max_right _ _) i).2⟩
    · rw [h]
      exact fun i => (hw.2.2 _ (le_max_right _ _) i).1
  intro μ ref t ht
  have hx : inside (masses z) := ⟨fun i => pow_pos (norm_pos_iff.mpr (hne i)) _,hz⟩
  obtain ⟨F,hF,g,_⟩ := H ⟨t,ht.le⟩ ht
  change ((P : Measure _).map G).map (endpoint t) = _
  rw [Measure.map_map (endpoint_meas _) hm]
  refine Eq.trans (Measure.map_congr ?_) (lifted_law ref hn hb ht hx hF g rfl)
  filter_upwards [he] with ω hw
  simp only [Function.comp_apply,endpoint,hw.2 t ht.le]
  rfl

end FlagAreas.Pinned
