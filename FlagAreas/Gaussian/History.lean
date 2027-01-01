module

public import FlagAreas.Gaussian.Evolution
public import FlagAreas.Endpoint.Probability

/-! The σ-algebra of the radial history and propagation through observation times. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching FlagAreas.Geometry FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n} {Z : ℝ → Ω → ℂ}
    {D : Directions n} {B : Cov n} {r : Fin n} {V : Frame n} {U : ℝ → Ω → Frame n}
    {u : Coord n} {b : ℝ} {k : Index n}
    {W : ℝ → Ω → ℂ} {E : Set Ω} {T : ℝ≥0}

def slice (Y : ℝ → Ω → Coord n) (t : ℝ≥0) : Set (Set Ω) :=
  {E | ∃ S, MeasurableSet S ∧ Y t ⁻¹' S = E}

@[instance_reducible] def history (Y : ℝ → Ω → Coord n) (T : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom (piiUnionInter (slice Y) (Iic T))

omit m in
theorem slice_pi (Y : ℝ → Ω → Coord n) (t : ℝ≥0) : IsPiSystem (slice Y t) := by
  rintro A ⟨E,hE,rfl⟩ B ⟨G,hG,rfl⟩ _
  exact ⟨E ∩ G,hE.inter hG,rfl⟩

omit m in
theorem past_meas (Y : ℝ → Ω → Coord n) (hs : 0 ≤ s) (ht : s ≤ T) :
    Measurable[history Y T] (Y s) := by
  intro S hS
  exact MeasurableSpace.measurableSet_generateFrom
    (subset_piiUnionInter (π := slice Y) (show (⟨s,hs⟩ : ℝ≥0) ∈ Iic T from ht) ⟨S,hS,rfl⟩)

theorem history_le (p : Observed ℱ Y) (T : ℝ≥0) : history Y T ≤ ℱ T := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨J,hJ,f,hf,rfl⟩
  let _ := ℱ T
  apply Finset.measurableSet_biInter
  intro i hi
  obtain ⟨S,hS,e⟩ := hf i hi
  rw [← e]
  have H := p (i:ℝ) i.val_nonneg
  rw [Real.toNNReal_coe] at H
  exact ℱ.mono (show i ≤ T from hJ hi) _ (H hS)

theorem seen (p : Observed ℱ Y) {J : Finset ℝ≥0} {f : ℝ≥0 → Set Ω}
    (hf : ∀ i ∈ J, f i ∈ slice Y i) : MeasurableSet[ℱ (J.sup id)] (⋂ i ∈ J, f i) :=
  history_le p _ _ (MeasurableSpace.measurableSet_generateFrom
    ⟨J,fun _ hi => Finset.le_sup (f := id) hi,f,hf,rfl⟩)

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem Paths.weighted_eq (p : Paths P ℱ Y Z) (u : Coord n) (k l : Index n) (E : Set Ω)
    (ht : 0 ≤ t) :
    weighted (P.restrict E) (Y t) (basis u Y Z k t) (power l) =
      momentOn P Y Z u E (k+l) t := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae p.paths] with x hx
  have H (j : Fin n) := ((hx.2.2 t ht).2 j).1
  simp only [basis,mixed_eq u _ _ H,power,Pi.add_apply,pow_add,Finset.prod_mul_distrib,
    Complex.ofReal_mul,mul_assoc]

theorem Match.inter (h : Match P Y Z W u E t)
    (p : Paths P ℱ Y Z) (q : Paths P ℱ Y W) (ht : 0 ≤ t)
    (hy : ∀ᵐ x ∂P, Simplex (Y t x)) {S : Set (Coord n)} (hs : MeasurableSet S) :
    Match P Y Z W u ((Y t ⁻¹' S) ∩ E) t := by
  intro k
  have hm : Measurable (Y t) := (p.radial t ht).mono (ℱ.le _) le_rfl
  have F := weighted_functional hm (ae_restrict_of_ae hy) ((p.integrable u k ht).restrict (s := E))
  have G := weighted_functional hm (ae_restrict_of_ae hy) ((q.integrable u k ht).restrict (s := E))
  have H := F.ext_event G (fun l =>
    (p.weighted_eq u k l E ht).trans ((h _).trans (q.weighted_eq u k l E ht).symm)) hs
  rw [weighted_event hm hs,weighted_event hm hs,Measure.restrict_restrict (hm hs)] at H
  exact H


theorem Match.cylinder (init : Match P Y Z W u univ 0)
    (q : Tests P ℱ Y Z u b) (p : Tests P ℱ Y W u b)
    (hy : ∀ t, 0 ≤ t → ∀ᵐ x ∂P, Simplex (Y t x))
    {J : Finset ℝ≥0} {f : ℝ≥0 → Set Ω} (hf : ∀ i ∈ J, f i ∈ slice Y i) :
    Match P Y Z W u (⋂ i ∈ J, f i) (J.sup id : ℝ≥0) := by
  induction J using Finset.induction_on_max with
  | empty => simpa using init
  | insert t J hlt ih =>
    have hf' : ∀ i ∈ J, f i ∈ slice Y i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨S,hs,eq⟩ := hf t (Finset.mem_insert_self _ _)
    have hle : J.sup id ≤ t := Finset.sup_le fun v hv => (hlt v hv).le
    have H := (ih hf').propagate q p (J.sup id).val_nonneg
      (by rw [Real.toNNReal_coe]; exact seen q.radial hf') (t := t) hle
    rw [Finset.sup_insert,id_eq,sup_eq_left.mpr hle,Finset.set_biInter_insert,← eq]
    exact H.inter q.toPaths p.toPaths t.val_nonneg (hy _ t.val_nonneg) hs

theorem Match.past (init : Match P Y Z W u univ 0)
    (q : Tests P ℱ Y Z u b) (p : Tests P ℱ Y W u b)
    (hy : ∀ t, 0 ≤ t → ∀ᵐ x ∂P, Simplex (Y t x))
    (hE : MeasurableSet[history Y T] E) : Match P Y Z W u E T := by
  have hall := init.propagate q p le_rfl MeasurableSet.univ T.val_nonneg
  have hle := (history_le q.radial T).trans (ℱ.le T)
  refine MeasurableSpace.induction_on_inter (m := history Y T)
    (C := fun E _ => Match P Y Z W u E T) rfl
    (isPiSystem_piiUnionInter _ (slice_pi Y) _) ?_ ?_ ?_ ?_ E hE
  · intro k
    simp [momentOn]
  · rintro _ ⟨J,hJ,f,hf,rfl⟩
    exact (init.cylinder q p hy hf).propagate q p (J.sup id).val_nonneg
      (by rw [Real.toNNReal_coe]; exact seen q.radial hf)
      (show J.sup id ≤ T from Finset.sup_le fun i hi => hJ hi)
  · intro A hm ih k
    have H := hall k
    have H' := ih k
    simp only [momentOn,setIntegral_univ] at H H' ⊢
    erw [setIntegral_compl (hle _ hm) (q.integrable u k T.val_nonneg),
      setIntegral_compl (hle _ hm) (p.integrable u k T.val_nonneg),H,H']
    rfl
  · intro f hd hm ih k
    unfold momentOn
    erw [integral_iUnion (fun i => hle _ (hm i)) hd (q.integrable u k T.val_nonneg).integrableOn,
      integral_iUnion (fun i => hle _ (hm i)) hd (p.integrable u k T.val_nonneg).integrableOn]
    exact tsum_congr fun i => ih i k

end FlagAreas.Gaussian
