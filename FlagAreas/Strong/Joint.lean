module

public import FlagAreas.Strong.Realize

/-! The input law depends only on the initial distribution and the Brownian rates. -/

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


open Uniqueness (slice slice_pi generate)

abbrev Value (n : ℕ) := Axes n → ℝ

def values (B : Noise n Ω) (s : ℝ) (x : Ω) : Value n := fun i => B i.1 i.2 s x

def record (B : Noise n Ω) (x : Ω) (s : ℝ≥0) := values B s x

omit [IsProbabilityMeasure P] in
theorem current (b : Brownian P ℱ B c) (hs : 0 ≤ s) :
    Measurable[ℱ s.toNNReal] (values B s) := by
  have hb := b.adapted
  let _ := ℱ s.toNNReal
  exact Measurable.of_eval fun i => hb _ _ s hs

omit [IsProbabilityMeasure P] in
theorem read (b : Brownian P ℱ B c) (hs : 0 ≤ s) : Measurable (values B s) :=
  (current b hs).mono (ℱ.le _) le_rfl

variable {A : Set Ω} {D : Set Γ}

theorem advance (b : Brownian P ℱ B c) (hs : 0 ≤ s) (ht : s ≤ t)
    (ha : MeasurableSet[ℱ s.toNNReal] A) :
    (P.restrict A).map (values B t) =
      (((P.restrict A).map (values B s)).prod (gaussian c (t-s).toNNReal)).map
        (fun z => z.1 + z.2) := by
  have hm := read b hs
  have hd := (Rotate.delta_meas b hs ht).mono (ℱ.le _) le_rfl
  have K : (P.restrict A).map (fun x => (values B s x, delta B s t x)) =
      ((P.restrict A).map (values B s)).prod (gaussian c (t-s).toNNReal) := by
    symm
    apply Measure.prod_eq
    intro E F hE hF
    rw [Measure.map_apply (hm.prodMk hd) (hE.prod hF),Measure.map_apply hm hE,
      Measure.restrict_apply ((hm.prodMk hd) (hE.prod hF)),Measure.restrict_apply (hm hE)]
    have H := congrArg (fun μ : Measure (Value n) => μ F)
      (b.law hs ht (((current b hs) hE).inter ha))
    simp only [Measure.map_apply hd hF,Measure.restrict_apply (hd hF),smul_apply,
      smul_eq_mul] at H
    rw [← H]
    congr 1
    ext x
    simp [and_assoc,and_left_comm]
  rw [← K,Measure.map_map (show Measurable (fun z : Value n × Value n => z.1 + z.2) from measurable_fst.add measurable_snd) (hm.prodMk hd)]
  congr 1
  funext x i
  simp [values,Driver.delta]

theorem propagate (b : Brownian P ℱ B c) (y : Brownian Q 𝒢 Y c)
    (hs : 0 ≤ s) (ht : s ≤ t)
    (ha : MeasurableSet[ℱ s.toNNReal] A) (hd : MeasurableSet[𝒢 s.toNNReal] D)
    (h : (P.restrict A).map (values B s) = (Q.restrict D).map (values Y s)) :
    (P.restrict A).map (values B t) = (Q.restrict D).map (values Y t) := by
  rw [advance b hs ht ha,advance y hs ht hd,h]


variable {T' : Finset ℝ≥0} {g : ℝ≥0 → Set (ℝ≥0 → Value n)}

omit [IsProbabilityMeasure P] in
theorem seen (b : Brownian P ℱ B c) (ha : MeasurableSet[ℱ 0] A)
    (hf : ∀ t ∈ T', g t ∈ slice (Value n) t) :
    MeasurableSet[ℱ (↑(T'.sup id : ℝ≥0) : ℝ).toNNReal]
      (record B ⁻¹' (⋂ t ∈ T', g t) ∩ A) := by
  rw [Real.toNNReal_coe]
  have h (s : ℝ≥0) (hs : s ∈ T') :
      MeasurableSet[ℱ (T'.sup id)] (record B ⁻¹' g s) := by
    obtain ⟨E,he,h⟩ := hf s hs
    rw [← h]
    have K := current b s.coe_nonneg
    rw [Real.toNNReal_coe] at K
    exact (K.mono (ℱ.mono (Finset.le_sup (f := id) hs)) le_rfl) he
  simp only [preimage_iInter]
  exact (Finset.measurableSet_biInter T' h).inter (ℱ.mono bot_le _ ha)

theorem cylinder (b : Brownian P ℱ B c) (y : Brownian Q 𝒢 Y c)
    (ha : MeasurableSet[ℱ 0] A) (hd : MeasurableSet[𝒢 0] D)
    (init : (P.restrict A).map (values B 0) = (Q.restrict D).map (values Y 0))
    (hf : ∀ t ∈ T', g t ∈ slice (Value n) t) :
    (P.restrict (record B ⁻¹' (⋂ t ∈ T', g t) ∩ A)).map (values B ↑(T'.sup id)) =
    (Q.restrict (record Y ⁻¹' (⋂ t ∈ T', g t) ∩ D)).map (values Y ↑(T'.sup id)) := by
  induction T' using Finset.induction_on_max with
  | empty => simpa using init
  | insert t T hlt ih =>
    have hf' : ∀ u ∈ T, g u ∈ slice (Value n) u := fun u hu => hf u (Finset.mem_insert_of_mem hu)
    obtain ⟨E,he,eq⟩ := hf t (Finset.mem_insert_self _ _)
    have hle : T.sup id ≤ t := Finset.sup_le fun u hu => (hlt u hu).le
    have H := propagate b y (s := ↑(T.sup id : ℝ≥0)) (t := ↑t) (T.sup id).val_nonneg
      (show (T.sup id : ℝ≥0) ≤ (t:ℝ) from hle)
      (seen b ha hf') (seen y hd hf') (ih hf')
    rw [Finset.sup_insert, id_eq, sup_eq_left.mpr hle, Finset.set_biInter_insert,
      ← eq, preimage_inter, preimage_inter,inter_assoc,inter_assoc]
    have K := congrArg (fun μ : Measure (Value n) => μ.restrict E) H
    erw [Measure.restrict_map (read b t.coe_nonneg) he,Measure.restrict_map (read y t.coe_nonneg) he,
      Measure.restrict_restrict (read b t.coe_nonneg he),
      Measure.restrict_restrict (read y t.coe_nonneg he)] at K
    exact K


omit [IsProbabilityMeasure P] in
theorem zero_law (b : Brownian P ℱ B c) (A : Set Ω) :
    (P.restrict A).map (values B 0) = P A • Measure.dirac 0 := by
  have E : values B 0 =ᵐ[P.restrict A] (fun _ => 0) := by
    filter_upwards [ae_restrict_of_ae b.paths] with x hx
    exact funext fun i => (hx i.1 i.2).1
  rw [Measure.map_congr E,Measure.map_const,Measure.restrict_apply_univ]

theorem past_law (b : Brownian P ℱ B c) (y : Brownian Q 𝒢 Y c)
    (ha : MeasurableSet[ℱ 0] A) (hd : MeasurableSet[𝒢 0] D)
    (eq : P A = Q D) :
    (P.restrict A).map (record B) = (Q.restrict D).map (record Y) := by
  have hm : Measurable (record B) := Measurable.of_eval fun s => read b s.coe_nonneg
  have hn : Measurable (record Y) := Measurable.of_eval fun s => read y s.coe_nonneg
  refine ext_of_generate_finite _ (generate (Value n))
    (isPiSystem_piiUnionInter _ (slice_pi (Value n)) _) ?_ ?_
  · intro E he
    have hE : MeasurableSet E := (generate (Value n)).ge _ (MeasurableSpace.measurableSet_generateFrom he)
    rw [Measure.map_apply hm hE,Measure.map_apply hn hE,Measure.restrict_apply (hm hE),
      Measure.restrict_apply (hn hE)]
    obtain ⟨T,_,g,hg,rfl⟩ := he
    have H := congrArg (fun μ : Measure (Value n) => μ univ)
      (cylinder b y ha hd (by rw [zero_law b,zero_law y,eq]) hg)
    rw [Measure.map_apply (read b (T.sup id).coe_nonneg) MeasurableSet.univ,
      Measure.map_apply (read y (T.sup id).coe_nonneg) MeasurableSet.univ,
      preimage_univ,preimage_univ,Measure.restrict_apply_univ,Measure.restrict_apply_univ] at H
    exact H
  · rw [Measure.map_apply hm MeasurableSet.univ,Measure.map_apply hn MeasurableSet.univ,
      preimage_univ,preimage_univ,Measure.restrict_apply_univ,Measure.restrict_apply_univ,eq]

theorem matching (p : ContinuousFrame P ℱ U) (b : Brownian P ℱ B c)
    (hw : Measurable[𝒢 0] W) (y : Brownian Q 𝒢 Y c)
    (init : Q.map W = P.map (U 0)) : Matching P U B Q W Y := by
  unfold Matching
  apply Measure.ext_prod
  intro E F hE hF
  rw [Measure.map_apply (input_meas hw y) (hE.prod hF),
    Measure.map_apply (input_meas (start_meas p) b) (hE.prod hF)]
  have he := congrArg (fun μ : Measure (Frame n) => μ E) init
  rw [Measure.map_apply (hw.mono (𝒢.le _) le_rfl) hE,
    Measure.map_apply (Normal.observed p le_rfl) hE] at he
  have H := congrArg (fun μ : Measure (ℝ≥0 → Value n) => μ F)
    (past_law y b (hw hE) (start_meas p hE) he)
  have hm : Measurable (record B) := Measurable.of_eval fun s => read b s.coe_nonneg
  have hn : Measurable (record Y) := Measurable.of_eval fun s => read y s.coe_nonneg
  rw [Measure.map_apply hn hF,Measure.map_apply hm hF,Measure.restrict_apply (hn hF),
    Measure.restrict_apply (hm hF),inter_comm,inter_comm _ (U 0 ⁻¹' E)] at H
  exact H

end FlagAreas.Strong
