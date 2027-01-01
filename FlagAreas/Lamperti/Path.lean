module

public import FlagAreas.Lamperti.Law

/-! The canonical continuous path law of Euclidean Brownian motion. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Clock
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Lamperti

open FlagAreas.Euclidean
open scoped ComplexConjugate

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}
    {r t s a : ℝ} {z : Row n} {G : Ω → Pinned.Path n}

open Uniqueness (slice slice_pi generate)

namespace Brownian

variable {Z : ℝ → Ω → Row n} {W : ℝ → Γ → Row n} {A : Set Ω} {D : Set Γ}

abbrev Path (n : ℕ) := C(ℝ≥0,Row n)

structure Version (P : Measure Ω) (Z : ℝ → Ω → Row n) (F : Ω → Path n) : Prop where
  meas : Measurable F
  eq : ∀ᵐ w ∂P, ∀ t : ℝ≥0, F w t = Z t w

theorem version (p : Brownian P Z z) : ∃ F, Version P Z F := by
  have he : ∀ᵐ w ∂P, Continuous (tracePath Z w) :=
    p.paths.mono fun w hw => hw.2.comp_continuous NNReal.continuous_coe fun t => t.val_nonneg
  obtain ⟨E,hE,hm,h₀⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  classical
  let F (w : Ω) : Path n := if h : w ∈ E then 0 else
    ⟨tracePath Z w,of_not_not fun h' => h (hE h')⟩
  refine ⟨F,ContinuousMap.measurable_iff_eval.mpr fun t => ?_,?_⟩
  · have H : (fun w => F w t) = Eᶜ.indicator (Z t) := by
      funext w
      by_cases hw : w ∈ E <;> simp [F,hw,tracePath]
    rw [H]
    exact (p.obs t t.val_nonneg).indicator hm.compl
  filter_upwards [show ∀ᵐ w ∂P, w ∉ E by simpa [ae_iff] using h₀] with w hw t
  simp [F,hw,tracePath]

variable {F : Ω → Path n} {H : Γ → Path n}

def read (γ : Path n) (t : ℝ≥0) := γ t

theorem read_meas : Measurable (read (n := n)) :=
  Measurable.of_eval fun t => ContinuousMap.measurable_eval t

theorem read_set {E : Set (Path n)} (he : MeasurableSet E) :
    ∃ U, MeasurableSet U ∧ read ⁻¹' U = E := by
  let a := MeasurableSpace.comap (read (n := n)) inferInstance
  have hi : (ContinuousMap.measurableSpace : MeasurableSpace (Path n)) ≤ a := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    apply iSup_le
    intro t V hv
    obtain ⟨U,hU,rfl⟩ := hv
    exact ⟨_,measurable_pi_apply t hU,rfl⟩
  exact hi _ he

theorem Version.push (p : Version P Z F) : (P.map F).map read = P.map (tracePath Z) := by
  rw [Measure.map_map read_meas p.meas]
  exact Measure.map_congr (p.eq.mono fun w hw => funext hw)

theorem path_law [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (p : Brownian P Z z) (q : Brownian Q W z) (hp : Version P Z F) (hq : Version Q W H) :
    P.map F = Q.map H := by
  ext E he
  obtain ⟨U,hU,rfl⟩ := read_set he
  rw [← Measure.map_apply read_meas hU,← Measure.map_apply (μ := Q.map H) read_meas hU,
    hp.push,hq.push,p.trace_law q]

def safe (γ : Path n) := ∀ t i, γ t i ≠ 0

theorem safe_meas : MeasurableSet {γ : Path n | safe γ} := by
  have ho : IsOpen {z : Row n | ∀ i, z i ≠ 0} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (continuous_apply j) continuous_const
  have he : {γ : Path n | safe γ} =
      ⋂ N : ℕ, {γ : Path n | MapsTo γ (Icc 0 (N:ℝ≥0)) {z | ∀ i, z i ≠ 0}} := by
    ext γ
    simp only [mem_iInter,mem_ofPred_eq]
    refine ⟨fun h _ t _ => h t,fun h t => ?_⟩
    obtain ⟨N,hN⟩ := exists_nat_gt t
    exact h N ⟨bot_le,hN.le⟩
  rw [he]
  exact MeasurableSet.iInter fun _ =>
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc ho).measurableSet

end Brownian

end FlagAreas.Lamperti
