module

public import FlagAreas.Driver.Scalar

/-! Independence of the entire driving paths, including zero-rate coordinates. -/

open Filter Topology MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Driver

open SkewProduct (together)
open StrongRadial (Vector delta_meas pair_delta)

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

def replaceAxis (a : Axes n) (z : Vector n × Vector n) : Vector n :=
  fun i => if i = a then z.1 i else z.2 i

theorem replaceAxis_meas (a : Axes n) : Measurable (replaceAxis a) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i = a
  · simpa only [Function.comp_def,replaceAxis,h,↓reduceIte] using (measurable_pi_apply i).comp
      (measurable_fst (α := Vector n) (β := Vector n))
  · simpa only [Function.comp_def,replaceAxis,h,↓reduceIte] using (measurable_pi_apply i).comp
      (measurable_snd (α := Vector n) (β := Vector n))

theorem replaceAxis_law (a : Axes n) (c : Rates n) (r : ℝ≥0) :
    ((gaussian c r).prod (gaussian c r)).map (replaceAxis a) = gaussian c r := by
  symm
  apply Measure.pi_eq
  intro E he
  let L := fun i : Axes n => if i = a then E i else univ
  let R := fun i : Axes n => if i = a then univ else E i
  have H : replaceAxis a ⁻¹' (univ.pi E) = (univ.pi L) ×ˢ (univ.pi R) := by
    ext z
    simp only [mem_preimage,Set.mem_pi,mem_univ,true_implies,mem_prod]
    constructor
    · intro h
      constructor <;> intro i <;> specialize h i <;> by_cases e : i = a <;>
        (try subst i) <;> simp_all only [replaceAxis,L,R,↓reduceIte,mem_univ]
    · rintro ⟨hl,hr⟩ i
      specialize hl i
      specialize hr i
      by_cases e : i = a <;> (try subst i) <;> simp_all only [replaceAxis,L,R,↓reduceIte,mem_univ]
  rw [Measure.map_apply (replaceAxis_meas a) (.univ_pi he),H,Measure.prod_prod]
  unfold gaussian
  rw [Measure.pi_pi,Measure.pi_pi,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by by_cases e : i = a <;> simp [L,R,e]

def resample (a : Axes n) (B : Noise n Ω) : Noise n (Ω × Ω) :=
  fun i j t z => if (i,j) = a then B i j t z.1 else B i j t z.2

theorem Brownian.resampled (b : Brownian P ℱ B c) (a : Axes n) :
    Brownian (P.prod P) (together ℱ ℱ) (resample a B) c := by
  constructor
  · intro i j t ht
    have H := b.adapted i j t ht
    let _ := ℱ t.toNNReal
    change Measurable (fun z : Ω × Ω => if (i,j) = a then B i j t z.1 else B i j t z.2)
    by_cases h : (i,j) = a
    · simp only [h,↓reduceIte]
      exact H.comp measurable_fst
    · simp only [h,↓reduceIte]
      exact H.comp measurable_snd
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae b.paths,
      Measure.quasiMeasurePreserving_snd.ae b.paths] with z hx hy i j
    by_cases h : (i,j) = a
    · simpa only [resample,h,↓reduceIte] using hx i j
    · simpa only [resample,h,↓reduceIte] using hy i j
  intro s t hs ht A ha
  have H : delta (resample a B) s t = replaceAxis a ∘ Prod.map (delta B s t) (delta B s t) := by
    funext z i
    by_cases h : i = a <;> simp [delta,resample,replaceAxis,h]
  have md := delta_meas b hs ht
  rw [H,← Measure.map_map (replaceAxis_meas a) (md.prodMap md),pair_delta b hs ht ha,
    Measure.map_smul,replaceAxis_law]
  exact (replaceAxis_meas a).aemeasurable

theorem Brownian.independent (b : Brownian P ℱ B c) : iIndepFun (path B) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S D hD
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hD' := fun k (hk : k ∈ S) => hD k (Finset.mem_insert_of_mem hk)
    let E := ⋂ i ∈ insert a S, (fun u : ℝ≥0 → Vector n => fun t => u t i) ⁻¹' D i
    have hE : MeasurableSet E := by
      apply MeasurableSet.biInter (insert a S).countable_toSet
      intro i hi
      exact (Measurable.of_eval fun t => (measurable_pi_apply i).comp (measurable_pi_apply t))
        (hD i hi)
    have H := Strong.past_law b (b.resampled a) (A := univ) (D := univ) .univ .univ
      (by simp)
    rw [Measure.restrict_univ,Measure.restrict_univ] at H
    have G := congrArg (fun ν : Measure (ℝ≥0 → Vector n) => ν E) H
    have mB : Measurable (Strong.record B) := Measurable.of_eval fun s => Strong.read b s.coe_nonneg
    have mR : Measurable (Strong.record (resample a B)) :=
      Measurable.of_eval fun s => Strong.read (b.resampled a) s.coe_nonneg
    rw [Measure.map_apply mB hE,Measure.map_apply mR hE] at G
    have he : Strong.record (resample a B) ⁻¹' E =
        (path B a ⁻¹' D a) ×ˢ (⋂ i ∈ S, path B i ⁻¹' D i) := by
      ext z
      simp only [mem_preimage,E,mem_iInter,mem_prod,Finset.forall_mem_insert]
      have K (i : Axes n) (hi : i ∈ S) : i ≠ a := fun e => ha (e ▸ hi)
      simp only [Strong.record,Strong.values,resample,Prod.mk.eta,ite_true]
      exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by
        simp only [K i hi,ite_false]
        rfl
    rw [he,Measure.prod_prod,ih hD'] at G
    rw [Finset.prod_insert ha]
    simp only [E,preimage_iInter] at G
    exact G

end FlagAreas.Driver
