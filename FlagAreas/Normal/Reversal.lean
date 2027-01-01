module

public import FlagAreas.Normal.Future

/-! Time reversal of the stationary flag path on every deterministic time interval. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

open Uniqueness Construction

def elapsed (T t : ℝ≥0) : ℝ := min (t:ℝ) T

def remaining (T t : ℝ≥0) : ℝ := T - elapsed T t

theorem elapsed_nn (T t : ℝ≥0) : 0 ≤ elapsed T t := le_min t.val_nonneg T.val_nonneg

theorem remaining_nn (T t : ℝ≥0) : 0 ≤ remaining T t := sub_nonneg.mpr (min_le_right _ _)

def segment (X : ℝ → Ω → FullFlag n) (a : ℝ≥0 → ℝ) (x : Ω) (t : ℝ≥0) := X (a t) x

theorem segment_meas (p : Diffusion P ℱ X) {a : ℝ≥0 → ℝ} (ha : ∀ t, 0 ≤ a t) :
    Measurable (segment X a) := Measurable.of_eval fun t => p.observed (ha t)

variable {T : ℝ≥0} {S : Finset ℝ≥0} {f : ℝ≥0 → Set (ℝ≥0 → FullFlag n)}
    [IsProbabilityMeasure P] [NeZero n]

theorem cylinder_reverse (p : Diffusion P ℱ X) (h : P.map (X 0) = volume n)
    (T : ℝ≥0) (hf : ∀ t ∈ S, f t ∈ slice (FullFlag n) t) :
    let A := segment X (elapsed T) ⁻¹' ⋂ t ∈ S, f t
    let B := segment X (remaining T) ⁻¹' ⋂ t ∈ S, f t
    let u := S.sup id
    MeasurableSet[ℱ (elapsed T u).toNNReal] A ∧ Future P ℱ X (remaining T u) B ∧
      (P.restrict A).map (X (elapsed T u)) = (P.restrict B).map (X (remaining T u)) := by
  induction S using Finset.induction_on_max with
  | empty =>
    simp only [Finset.sup_empty,Finset.notMem_empty,iInter_of_empty,
      iInter_univ,preimage_univ,Measure.restrict_univ]
    exact ⟨MeasurableSet.univ,future_univ _,(p.stationary h (elapsed_nn _ _)).trans
      (p.stationary h (remaining_nn _ _)).symm⟩
  | insert t S hlt ih =>
    have hf' : ∀ u ∈ S, f u ∈ slice (FullFlag n) u := fun u hu => hf u (Finset.mem_insert_of_mem hu)
    obtain ⟨E,he,eq⟩ := hf t (Finset.mem_insert_self _ _)
    have hle : S.sup id ≤ t := Finset.sup_le fun u hu => (hlt u hu).le
    obtain ⟨ha,hb,H⟩ := ih hf'
    obtain ⟨Q,V,q,hi,hq⟩ := matrix_solution (1 : Frame n) direction_skew
    have hu : elapsed T (S.sup id) ≤ elapsed T t := min_le_min_right _ hle
    have hv : remaining T t ≤ remaining T (S.sup id) := sub_le_sub_left hu _
    have hb' := hb.earlier p q hq hi (remaining_nn T t) hv
    have K := p.transition q hq hi (elapsed_nn _ _) ha hu
    have L := hb.reverse p h q hq hi (remaining_nn _ _) hv
    rw [H,← show remaining T (S.sup id) - remaining T t = elapsed T t - elapsed T (S.sup id)
      by unfold remaining; ring,← L] at K
    dsimp only
    rw [Finset.sup_insert,id_eq,sup_eq_left.mpr hle,Finset.set_biInter_insert,
      ← eq,preimage_inter,preimage_inter]
    refine ⟨(p.seen (elapsed_nn _ _) le_rfl he).inter
      (ℱ.mono (Real.toNNReal_mono hu) _ ha),hb'.add p (remaining_nn _ _) he,?_⟩
    have G := congrArg (fun μ : Measure (FullFlag n) => μ.restrict E) K
    have hm := p.observed (elapsed_nn T t)
    have hn := p.observed (remaining_nn T t)
    erw [Measure.restrict_map hm he,Measure.restrict_map hn he,
      Measure.restrict_restrict (hm he),Measure.restrict_restrict (hn he)] at G
    exact G

/-- Reversing a stationary path on [0,T] leaves its distribution unchanged.
Both paths are extended constantly past T. -/
theorem Diffusion.time_reversal (p : Diffusion P ℱ X) (h : P.map (X 0) = volume n) (T : ℝ≥0) :
    P.map (segment X (elapsed T)) = P.map (segment X (remaining T)) := by
  have hm := segment_meas p (elapsed_nn T)
  have hn := segment_meas p (remaining_nn T)
  refine ext_of_generate_finite _ (generate (FullFlag n))
    (isPiSystem_piiUnionInter _ (slice_pi (FullFlag n)) _) ?_ ?_
  · intro E he
    have H : MeasurableSet E := (generate (FullFlag n)).ge _
      (MeasurableSpace.measurableSet_generateFrom he)
    rw [Measure.map_apply hm H,Measure.map_apply hn H]
    obtain ⟨S,_,f,hf,rfl⟩ := he
    have K := congrArg (fun μ : Measure (FullFlag n) => μ univ)
      (cylinder_reverse p h T hf).2.2
    erw [Measure.map_apply (p.observed (elapsed_nn T (S.sup id))) MeasurableSet.univ,
      Measure.map_apply (p.observed (remaining_nn T (S.sup id))) MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ,Measure.restrict_apply_univ] at K
    exact K
  · rw [Measure.map_apply hm MeasurableSet.univ,Measure.map_apply hn MeasurableSet.univ,
      preimage_univ,preimage_univ]

end FlagAreas.Normal
