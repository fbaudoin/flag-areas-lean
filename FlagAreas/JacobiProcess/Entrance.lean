module

public import FlagAreas.JacobiProcess.NoHit

/-! Simultaneous positivity after time zero for every coordinate of shape at least one. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}


open FlagAreas.Construction
open scoped NNReal
open SimplexJacobi (raw raw_cont)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Point n} {z : Point n}
open FlagAreas.Normal (center centered mask_major offset later)
open SimplexJacobi (generator)
variable {i : Fin (n+1)} {A : Set Ω}

theorem Motion.tests (p : Motion P ℱ X u z) (i : Fin (n+1)) (a : ℝ≥0) :
    Tests P (later ℱ a) (offset a X) u i := by
  intro k
  have hf := trunc_poly i k
  have hg := SimplexJacobi.preserves u hf
  have h : LocalTest P ℱ (fun t ω => truncLog i k (X t ω).val)
      (fun t ω => generator u (truncLog i k) (X t ω).val) :=
    LocalTest.of_complex (p.problem.test hf)
  apply Normal.restart a h
  · exact (hf.continuous.measurable.comp
      (measurable_subtypeVal.comp (p.adapted a))).stronglyMeasurable
  · exact (point_int (μ := P.map (X a)) (f := fun w => truncLog i k w.val)
      (hf.continuous.comp continuous_subtypeVal)).comp_measurable (p.meas a.val_nonneg)
  exact .of_forall fun ω =>
    (hg.continuous.comp continuous_subtypeVal).comp_continuousOn (p.paths ω)

theorem Motion.no_return (p : Motion P ℱ X u z) (hu : 1 ≤ (u i).val) (a : ℝ≥0) :
    ∀ᵐ ω ∂P, 0 < (X a ω).val i → ∀ t : ℝ, a ≤ t → 0 < (X t ω).val i := by
  let Y := offset a X
  have hm : Measurable[later ℱ a 0] (fun ω => (Y 0 ω).val i) := by
    change Measurable[ℱ (a+0)] (fun ω => (X (a+0) ω).val i)
    simp only [add_zero]
    exact (measurable_pi_apply i).comp (measurable_subtypeVal.comp ((p.adapted a).mono (ℱ.mono (by simp : a ≤ a+0)) le_rfl))
  have hc (ω : Ω) : ContinuousOn (fun s => Y s ω) (Ici 0) :=
    (p.paths ω).comp (f := fun s => (a:ℝ)+s) (by fun_prop) fun _ hs => add_nonneg a.val_nonneg hs
  let b (k : ℕ) := 1 / ((k:ℝ)+1)
  have H (N k : ℕ) : ∀ᵐ ω ∂P, ¬(b k ≤ (Y 0 ω).val i ∧ ∃ t ∈ Icc (0 : ℝ) (N : ℝ≥0),
      (Y t ω).val i = 0) := by
    rw [ae_iff]
    simp only [not_not]
    exact no_hit hu (show 0 < b k by unfold b; positivity)
      (hm measurableSet_Ici) (fun _ hw => hw) hc (p.tests i a) (N:ℝ≥0)
  filter_upwards [ae_all_iff.mpr (fun N => ae_all_iff.mpr (H N))] with ω hω hi t ht
  obtain ⟨N,hN⟩ := exists_nat_ge (t-a)
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hi
  refine lt_of_le_of_ne ((X t ω).property.1 i).1 fun he =>
    hω N k ⟨by simpa [Y,offset,b] using hk.le,t-a,⟨sub_nonneg.mpr ht,by simpa using hN⟩,?_⟩
  simpa [Y,offset] using he.symm

theorem Motion.inside (p : Motion P ℱ X u z) (ht : 0 < t) :
    ∀ᵐ ω ∂P, Dirichlet.inside (X t ω).val := by
  have H := interior u z.property ht
  rw [← p.marginal ht.le] at H
  exact ae_of_ae_map (measurable_subtypeVal.comp (p.meas ht.le)).aemeasurable H

theorem Motion.entrance (p : Motion P ℱ X u z) (hu : 1 ≤ (u i).val) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t → 0 < (X t ω).val i := by
  have H (k : ℕ) : ∀ᵐ ω ∂P, ∀ t : ℝ, 1 / ((k:ℝ)+1) ≤ t → 0 < (X t ω).val i := by
    have hk : 0 < 1 / ((k:ℝ)+1) := by positivity
    filter_upwards [p.inside hk,p.no_return hu ⟨_,hk.le⟩] with ω h g
    exact g (h.1 i)
  filter_upwards [ae_all_iff.mpr H] with ω h t ht
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt ht
  exact h k t hk.le

end FlagAreas.JacobiProcess
