module

public import FlagAreas.StrongRadial.Input
public import FlagAreas.Strong.Joint
public import FlagAreas.SkewProduct.Pair

/-! Splitting Brownian coordinates across independent copies. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongRadial

open ProbabilityTheory
open SkewProduct (together)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t : ℝ} [IsProbabilityMeasure P] {c : Rates n}

abbrev Vector (n : ℕ) := Axes n → ℝ

def splice (z : Vector n × Vector n) : Vector n :=
  fun i => if i.1 < i.2 then z.1 i else z.2 i

theorem splice_meas : Measurable (splice (n := n)) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i.1 < i.2
  · simpa only [Function.comp_def,splice,h,↓reduceIte] using (measurable_pi_apply i).comp
      (measurable_fst (α := Vector n) (β := Vector n))
  · simpa only [Function.comp_def,splice,h,↓reduceIte] using (measurable_pi_apply i).comp
      (measurable_snd (α := Vector n) (β := Vector n))

theorem splice_law (c : Rates n) (r : ℝ≥0) :
    ((gaussian c r).prod (gaussian c r)).map splice = gaussian c r := by
  symm
  apply Measure.pi_eq
  intro E he
  let L := fun i : Axes n => if i.1 < i.2 then E i else univ
  let R := fun i : Axes n => if i.1 < i.2 then univ else E i
  have H : splice ⁻¹' (univ.pi E) = (univ.pi L) ×ˢ (univ.pi R) := by
    ext z
    simp only [mem_preimage,Set.mem_pi,mem_univ,true_implies,mem_prod]
    constructor
    · intro h
      constructor <;> intro i <;> specialize h i <;> by_cases e : i.1 < i.2 <;>
        simp_all only [splice,L,R,↓reduceIte,mem_univ]
    · rintro ⟨hl,hr⟩ i
      specialize hl i
      specialize hr i
      by_cases e : i.1 < i.2 <;> simp_all only [splice,L,R,↓reduceIte,mem_univ]
  rw [Measure.map_apply splice_meas (.univ_pi he),H,Measure.prod_prod]
  unfold gaussian
  rw [Measure.pi_pi,Measure.pi_pi,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by by_cases e : i.1 < i.2 <;> simp [L,R,e]

def split (B : Noise n Ω) : Noise n (Ω × Ω) :=
  fun i j t z => if i < j then B i j t z.1 else B i j t z.2

omit [IsProbabilityMeasure P] in
theorem delta_meas (b : Brownian P ℱ B c) (hs : 0 ≤ s) (ht : s ≤ t) :
    Measurable (delta B s t) :=
  Measurable.of_eval fun i =>
    ((b.adapted i.1 i.2 t (hs.trans ht)).mono (ℱ.le _) le_rfl).sub
      ((b.adapted i.1 i.2 s hs).mono (ℱ.le _) le_rfl)


theorem pair_delta (b : Brownian P ℱ B c) (hs : 0 ≤ s) (ht : s ≤ t)
    {A : Set (Ω × Ω)} (ha : MeasurableSet[together ℱ ℱ s.toNNReal] A) :
    ((P.prod P).restrict A).map (Prod.map (delta B s t) (delta B s t)) =
      (P.prod P) A • (gaussian c (t-s).toNNReal).prod (gaussian c (t-s).toNNReal) := by
  let G := gaussian c (t-s).toNNReal
  let D := Prod.map (delta B s t) (delta B s t)
  have md : Measurable D := ((delta_meas b hs ht).comp measurable_fst).prodMk
    ((delta_meas b hs ht).comp measurable_snd)
  ext E he
  let S := (P.prod P).restrict (D ⁻¹' E)
  let T := (G.prod G) E • (P.prod P)
  have h := MeasurableSpace.prod_mono (ℱ.le s.toNNReal) (ℱ.le s.toNNReal)
  have K : S.trim h = T.trim h := by
    have hsfin : IsFiniteMeasure (S.trim h) := ⟨by rw [trim_measurableSet_eq h MeasurableSet.univ];exact measure_lt_top _ _⟩
    refine @Measure.ext_prod Ω Ω (ℱ s.toNNReal) (ℱ s.toNNReal) _ _ hsfin ?_
    intro L R hl hr
    have H : MeasurableSet[(ℱ s.toNNReal).prod (ℱ s.toNNReal)] (L ×ˢ R) := by
      let _ := ℱ s.toNNReal
      exact hl.prod hr
    rw [trim_measurableSet_eq h H,trim_measurableSet_eq h H]
    have eq : ((P.restrict L).prod (P.restrict R)).map D = (P L * P R) • G.prod G := by
      unfold D
      rw [← Measure.map_prod_map _ _ (delta_meas b hs ht) (delta_meas b hs ht)]
      apply Measure.ext_prod
      intro U V _ _
      rw [Measure.prod_prod,b.law hs ht hl,b.law hs ht hr,smul_apply,
        smul_apply,smul_apply,Measure.prod_prod]
      simp only [smul_eq_mul,G]
      ac_rfl
    have z := congrArg (fun μ : Measure (Vector n × Vector n) => μ E) eq
    simp only [Measure.prod_restrict,Measure.map_apply md he,Measure.restrict_apply (md he),
      smul_apply,smul_eq_mul] at z
    unfold S T
    rw [Measure.restrict_apply' (md he),inter_comm,z,smul_apply,Measure.prod_prod,
      smul_eq_mul,mul_comm]
  have z := congrArg (fun μ : @Measure (Ω × Ω) ((ℱ s.toNNReal).prod (ℱ s.toNNReal)) => μ A) K
  simp only [trim_measurableSet_eq h ha,S,T,Measure.restrict_apply' (md he),smul_apply,
    smul_eq_mul] at z
  change ((P.prod P).restrict A).map D E = _
  rw [Measure.map_apply md he,Measure.restrict_apply (md he),inter_comm,z,smul_apply,
    smul_eq_mul,mul_comm]


theorem split_brownian (b : Brownian P ℱ B c) :
    Brownian (P.prod P) (together ℱ ℱ) (split B) c := by
  constructor
  · intro i j t ht
    have H := b.adapted i j t ht
    let _ := ℱ t.toNNReal
    change Measurable (fun z : Ω × Ω => if i < j then B i j t z.1 else B i j t z.2)
    by_cases h : i < j
    · simp only [h,↓reduceIte]
      exact H.comp measurable_fst
    · simp only [h,↓reduceIte]
      exact H.comp measurable_snd
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae b.paths,
      Measure.quasiMeasurePreserving_snd.ae b.paths] with z hx hy i j
    by_cases h : i < j
    · simpa only [split,h,↓reduceIte] using hx i j
    · simpa only [split,h,↓reduceIte] using hy i j
  intro s t hs ht A ha
  have H : delta (split B) s t = splice ∘ Prod.map (delta B s t) (delta B s t) := by
    funext z i
    by_cases h : i.1 < i.2 <;> simp [Driver.delta,split,splice,h]
  have md := delta_meas b hs ht
  rw [H,← Measure.map_map splice_meas (md.prodMap md),pair_delta b hs ht ha,
    Measure.map_smul,splice_law]
  exact splice_meas.aemeasurable

end FlagAreas.StrongRadial
