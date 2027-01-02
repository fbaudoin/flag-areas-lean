module

public import FlagAreas.JacobiProcess.Strong
public import FlagAreas.Change.Events

/-! Finite-horizon radial laws determined by conditional monomials. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}


open scoped NNReal
open FlagAreas.Uniqueness
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m} {Y : ℝ → Ω → Coord (n+1)} {v : Coord (n+1)}
  {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
  {𝒢 : Filtration ℝ≥0 k} {Z : ℝ → Γ → Coord (n+1)}
  {μ : Measure (Coord (n+1))} {T : ℝ≥0}

structure Window (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (Y : ℝ → Ω → Coord (n+1))
    (μ : Measure (Coord (n+1))) (v x : Coord (n+1)) (T : ℝ≥0) : Prop where
  start : ∀ᵐ ω ∂P, Y 0 ω = x
  adapted : ∀ r : ℝ≥0, Measurable[ℱ r] (Y r)
  support : ∀ r : ℝ≥0, r ≤ T → ∀ᵐ ω ∂P, Simplex (Y r ω)
  evolve : ∀ a b : ℝ≥0, a ≤ b → b ≤ T → ∀ E, MeasurableSet[ℱ a] E → ∀ l : Index (n+1),
    (∫ ω in E, (power l (Y b ω):ℂ) ∂P) = Change.evolve μ v (P.restrict E) (Y a) a l b

omit [IsProbabilityMeasure P] in
theorem Window.meas (p : Window P ℱ Y μ v x T) (a : ℝ≥0) : Measurable (Y a) :=
  (p.adapted a).mono (ℱ.le _) le_rfl

theorem Window.next (p : Window P ℱ Y μ v x T) (q : Window Q 𝒢 Z μ v x T)
    (ref : Reference μ) {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ T)
    {A : Set Ω} {B : Set Γ} (hA : MeasurableSet[ℱ a] A) (hB : MeasurableSet[𝒢 a] B)
    (he : (P.restrict A).map (Y a) = (Q.restrict B).map (Z a)) :
    (P.restrict A).map (Y b) = (Q.restrict B).map (Z b) := by
  have H := weighted_functional (p.meas b) (ae_restrict_of_ae (s := A) (p.support b hb))
    (integrable_const (1:ℂ))
  have K := weighted_functional (q.meas b) (ae_restrict_of_ae (s := B) (q.support b hb))
    (integrable_const (1:ℂ))
  have h (l : Index (n+1)) : weighted (P.restrict A) (Y b) (fun _ => 1) (power l) =
      weighted (Q.restrict B) (Z b) (fun _ => 1) (power l) := by
    simp only [weighted,one_mul,p.evolve a b hab hb A hA,q.evolve a b hab hb B hB,Change.evolve]
    have hm := Change.flow_meas ref (Nat.succ_pos n) v l (b-a)
    rw [← integral_map (p.meas a).aemeasurable hm.aestronglyMeasurable,
      ← integral_map (q.meas a).aemeasurable hm.aestronglyMeasurable,he]
  ext D hd
  rw [Measure.map_apply (p.meas b) hd,Measure.map_apply (q.meas b) hd]
  have E := H.ext_event K h hd
  rw [weighted_event (p.meas b) hd,weighted_event (q.meas b) hd] at E
  simpa [setIntegral_const,measureReal_def,ENNReal.toReal_eq_toReal_iff',
    measure_ne_top] using E

def clip (T : ℝ≥0) (Y : ℝ → Ω → Coord (n+1)) (ω : Ω) (r : ℝ≥0) :=
  Y (min r T : ℝ≥0) ω

variable {L : Finset ℝ≥0} {f : ℝ≥0 → Set (ℝ≥0 → Coord (n+1))}

omit [IsProbabilityMeasure P] in
theorem Window.seen (p : Window P ℱ Y μ v x T) (hf : ∀ t ∈ L, f t ∈ slice (Coord (n+1)) t) :
    MeasurableSet[ℱ (min (L.sup id) T)] (clip T Y ⁻¹' ⋂ t ∈ L, f t) := by
  simp only [preimage_iInter]
  have hread := p.adapted
  let _ := ℱ (min (L.sup id) T)
  apply Finset.measurableSet_biInter
  intro t ht
  obtain ⟨E,he,eq⟩ := hf t ht
  rw [← eq]
  exact (hread (min t T)).mono (ℱ.mono (min_le_min (Finset.le_sup (f := id) ht) le_rfl)) le_rfl he

theorem Window.cylinder (p : Window P ℱ Y μ v x T) (q : Window Q 𝒢 Z μ v x T)
    (ref : Reference μ) (hf : ∀ t ∈ L, f t ∈ slice (Coord (n+1)) t) :
    (P.restrict (clip T Y ⁻¹' ⋂ t ∈ L, f t)).map (Y (min (L.sup id) T : ℝ≥0)) =
    (Q.restrict (clip T Z ⁻¹' ⋂ t ∈ L, f t)).map (Z (min (L.sup id) T : ℝ≥0)) := by
  induction L using Finset.induction_on_max with
  | empty =>
    simp only [Finset.sup_empty,bot_eq_zero,zero_le,min_eq_left,NNReal.coe_zero,
      Finset.notMem_empty,iInter_of_empty,iInter_univ,preimage_univ,Measure.restrict_univ]
    rw [Measure.map_congr (show Y 0 =ᵐ[P] fun _ => x from p.start),
      Measure.map_congr (show Z 0 =ᵐ[Q] fun _ => x from q.start),Measure.map_const,
      Measure.map_const,measure_univ,measure_univ]
  | insert t L hlt ih =>
    have hf' : ∀ a ∈ L, f a ∈ slice (Coord (n+1)) a := fun a ha => hf a (Finset.mem_insert_of_mem ha)
    obtain ⟨E,he,eq⟩ := hf t (Finset.mem_insert_self _ _)
    have hle : L.sup id ≤ t := Finset.sup_le fun a ha => (hlt a ha).le
    have H := p.next q ref (min_le_min hle le_rfl) (min_le_right t T)
      (p.seen hf') (q.seen hf') (ih hf')
    rw [Finset.sup_insert,id_eq,sup_eq_left.mpr hle,Finset.set_biInter_insert,
      ← eq,preimage_inter,preimage_inter]
    have K := congrArg (fun μ : Measure (Coord (n+1)) => μ.restrict E) H
    erw [Measure.restrict_map (p.meas (min t T)) he,
      Measure.restrict_map (q.meas (min t T)) he,
      Measure.restrict_restrict (p.meas (min t T) he),
      Measure.restrict_restrict (q.meas (min t T) he)] at K
    exact K

theorem Window.law (p : Window P ℱ Y μ v x T) (q : Window Q 𝒢 Z μ v x T)
    (ref : Reference μ) : P.map (clip T Y) = Q.map (clip T Z) := by
  have hp : Measurable (clip T Y) := Measurable.of_eval fun t => p.meas (min t T)
  have hq : Measurable (clip T Z) := Measurable.of_eval fun t => q.meas (min t T)
  refine ext_of_generate_finite _ (generate (Coord (n+1)))
    (isPiSystem_piiUnionInter _ (slice_pi (Coord (n+1))) _) ?_ ?_
  · intro E he
    have hm : MeasurableSet E := (generate (Coord (n+1))).ge _
      (MeasurableSpace.measurableSet_generateFrom he)
    rw [Measure.map_apply hp hm,Measure.map_apply hq hm]
    obtain ⟨L,_,f,hf,rfl⟩ := he
    have H := congrArg (fun μ : Measure (Coord (n+1)) => μ univ) (p.cylinder q ref hf)
    erw [Measure.map_apply (p.meas (min (L.sup id) T)) MeasurableSet.univ,
      Measure.map_apply (q.meas (min (L.sup id) T)) MeasurableSet.univ,
      preimage_univ,preimage_univ,Measure.restrict_apply_univ,Measure.restrict_apply_univ] at H
    exact H
  · rw [Measure.map_apply hp MeasurableSet.univ,
      Measure.map_apply hq MeasurableSet.univ,preimage_univ,preimage_univ,
      measure_univ,measure_univ]
end FlagAreas.JacobiProcess
