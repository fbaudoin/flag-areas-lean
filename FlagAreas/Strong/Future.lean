module

public import FlagAreas.Strong.Main
public import FlagAreas.Immersion.Density

/-! Splitting input paths into observed data and independent future increments. -/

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

variable {T : ℝ≥0} {A : Set Ω} {D : Set Γ}


def future (T : ℝ≥0) (B : Noise n Ω) : Noise n Ω :=
  fun i j s x => B i j (T+s) x - B i j T x

omit [IsProbabilityMeasure P] in
theorem later (b : Brownian P ℱ B c) (T : ℝ≥0) :
    Brownian P (Normal.later ℱ T) (future T B) c := by
  have E (s : ℝ) (hs : 0 ≤ s) : (T+s : ℝ).toNNReal = T + s.toNNReal := by
    rw [Real.toNNReal_add T.coe_nonneg hs,Real.toNNReal_coe]
  constructor
  · intro i j s hs
    have H := b.adapted i j _ (add_nonneg T.coe_nonneg hs)
    have K := b.adapted i j _ T.coe_nonneg
    rw [E _ hs] at H
    rw [Real.toNNReal_coe] at K
    let _ := ℱ (T+s.toNNReal)
    exact H.sub (K.mono (ℱ.mono le_self_add) le_rfl)
  · filter_upwards [b.paths] with x hx i j
    refine ⟨by simp [future],?_⟩
    exact ((hx i j).2.comp (continuous_const.add continuous_id).continuousOn
      (fun s hs => add_nonneg T.coe_nonneg hs)).sub continuousOn_const
  intro s t hs ht D ha
  have hD : MeasurableSet[ℱ (T+s : ℝ).toNNReal] D := by rw [E _ hs]; exact ha
  have H := b.law (add_nonneg T.coe_nonneg hs) (add_le_add_right ht (T:ℝ)) hD
  have eq : Driver.delta (future T B) s t = Driver.delta B (T+s) (T+t) := by
    funext x i
    simp [Driver.delta,future]
  rw [eq]
  simpa only [add_sub_add_left_eq_sub] using H

abbrev Tail (n : ℕ) := ℝ≥0 → Value n

def pair (T : ℝ≥0) (Z : Ω → Frame n) (B : Noise n Ω) (x : Ω) :=
  (cut T (input Z B x),record (future T B) x)

def join (T : ℝ≥0) (p : Input n × Tail n) : Input n :=
  (p.1.1,fun t => p.1.2 t + p.2 (t-T))

theorem join_meas (T : ℝ≥0) : Measurable (join (n := n) T) :=
  measurable_fst.fst.prodMk (Measurable.of_eval fun t =>
    ((measurable_pi_apply t).comp measurable_fst.snd).add
      ((measurable_pi_apply (t-T)).comp measurable_snd))

omit m in
theorem join_pair (T : ℝ≥0) (Z : Ω → Frame n) (B : Noise n Ω) :
    join T ∘ pair T Z B = input Z B := by
  funext x
  refine Prod.ext rfl (funext fun s => funext fun i => ?_)
  dsimp only [Function.comp_apply,join,pair,record,values,future,cut,input,Pi.add_apply]
  rcases le_total s T with h|h
  · simp [min_eq_left h,tsub_eq_zero_of_le h]
  · rw [min_eq_right h,NNReal.coe_sub h]
    simp


omit [IsProbabilityMeasure P] in
theorem condition (b : Brownian P ℱ B c) (ha : MeasurableSet[ℱ 0] A) :
    Brownian (cond P A) ℱ B c := by
  refine ⟨b.adapted,cond_absolutelyContinuous.ae_le b.paths,?_⟩
  intro s t hs ht E he
  have H := b.law hs ht (he.inter (ℱ.mono bot_le _ ha))
  unfold ProbabilityTheory.cond
  rw [Measure.restrict_smul,Measure.restrict_restrict (ℱ.le _ _ he),Measure.map_smul,H,
    smul_apply,Measure.restrict_apply (ℱ.le _ _ he),smul_smul,smul_eq_mul]
  exact ((Rotate.delta_meas b hs ht).mono (ℱ.le _) le_rfl).aemeasurable

theorem restricted (b : Brownian P ℱ B c) (ha : MeasurableSet[ℱ 0] A) :
    (P.restrict A).map (record B) = P A • P.map (record B) := by
  by_cases h : P A = 0
  · rw [Measure.restrict_eq_zero.mpr h,h,Measure.map_zero,zero_smul]
  have : IsProbabilityMeasure (cond P A) := cond_isProbabilityMeasure h
  have hu : MeasurableSet[ℱ 0] univ := by let _ := ℱ 0; exact .univ
  have H := past_law (condition b ha) b hu hu (by simp)
  rw [Measure.restrict_univ,Measure.restrict_univ] at H
  rw [← H,ProbabilityTheory.cond,Measure.map_smul,smul_smul,ENNReal.mul_inv_cancel h (measure_ne_top P A),one_smul]
  exact (Measurable.of_eval (f := record B) fun s => read b s.coe_nonneg).aemeasurable

variable {Z : Ω → Frame n}

omit [IsProbabilityMeasure P] in
theorem pair_meas (hw : Measurable[ℱ 0] Z) (b : Brownian P ℱ B c) (T : ℝ≥0) :
    Measurable (pair T Z B) :=
  ((cut_input hw b T).mono (ℱ.le _) le_rfl).prodMk
    (Measurable.of_eval fun s => read (later b T) s.coe_nonneg)

theorem split (hw : Measurable[ℱ 0] Z) (b : Brownian P ℱ B c)
    (ha : MeasurableSet[ℱ T] A) :
    (P.restrict A).map (pair T Z B) =
      ((P.restrict A).map (cut T ∘ input Z B)).prod (P.map (record (future T B))) := by
  symm
  have hm := cut_input hw b T
  have hx := hm.mono (ℱ.le _) le_rfl
  have hy : Measurable (record (future T B)) :=
    Measurable.of_eval fun s => read (later b T) s.coe_nonneg
  apply Measure.prod_eq
  intro E F hE hF
  rw [Measure.map_apply (pair_meas hw b T) (hE.prod hF),Measure.map_apply hx hE,
    Measure.restrict_apply (hx hE),Measure.restrict_apply (pair_meas hw b T (hE.prod hF))]
  have he : MeasurableSet[Normal.later ℱ T 0] ((cut T ∘ input Z B) ⁻¹' E ∩ A) := by
    change MeasurableSet[ℱ (T+0)] _
    rw [add_zero]
    exact (hm hE).inter ha
  have H := congrArg (fun μ : Measure (Tail n) => μ F) (restricted (later b T) he)
  simp only [Measure.map_apply hy hF,Measure.restrict_apply (hy hF),smul_apply,
    smul_eq_mul] at H
  rw [Measure.map_apply hy hF,← H]
  congr 1
  ext x
  simp [pair,and_assoc,and_left_comm]


open scoped ENNReal

omit [IsProbabilityMeasure P] in
theorem weighted_pair {X : Ω → Input n × Tail n} (hx : Measurable X)
    {μ : Measure (Input n)} {ν : Measure (Tail n)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (he : P.map X = μ.prod ν)
    {w : Input n → ℝ≥0∞} (hw : Measurable w)
    [IsFiniteMeasure (μ.withDensity w)]
    [IsFiniteMeasure (P.withDensity (w ∘ Prod.fst ∘ X))] :
    (P.withDensity (w ∘ Prod.fst ∘ X)).map X = (μ.withDensity w).prod ν := by
  apply Measure.ext_prod
  intro E F hE hF
  rw [Measure.map_apply hx (hE.prod hF),withDensity_apply _ (hx (hE.prod hF)),
    Measure.prod_prod,withDensity_apply _ hE]
  have H := lintegral_map (μ := P.restrict (X ⁻¹' E ×ˢ F)) (hw.comp measurable_fst) hx
  rw [← Measure.restrict_map hx (hE.prod hF),he,← Measure.prod_restrict] at H
  have K := lintegral_map (μ := (μ.restrict E).prod (ν.restrict F)) hw measurable_fst
  rw [Measure.map_fst_prod,Measure.restrict_apply_univ,lintegral_smul_measure] at K
  rw [mul_comm]
  exact H.symm.trans K.symm


theorem match_event (p : ContinuousFrame P ℱ U) (b : Brownian P ℱ B c)
    (hw : Measurable[𝒢 0] W) (y : Brownian Q 𝒢 Y c) (h : Matching P U B Q W Y)
    (hd : MeasurableSet[𝒢 T] D) :
    ∃ v : Ω → ℝ≥0∞, Measurable[ℱ T] v ∧ v ≤ᵐ[P] 1 ∧
      (Q.restrict D).map (input W Y) = (P.withDensity v).map (input (U 0) B) := by
  let L := cut T ∘ input (U 0) B
  let R := cut T ∘ input W Y
  let μ := (Q.restrict D).map R
  let ν := P.map L
  have hm := cut_input (start_meas p) b T
  have hn := cut_input hw y T
  have hL : Measurable L := hm.mono (ℱ.le _) le_rfl
  have hR : Measurable R := hn.mono (𝒢.le _) le_rfl
  have H : Q.map R = ν := by
    unfold R ν L
    rw [← Measure.map_map (cut_meas T) (input_meas hw y),
      show Q.map _ = P.map _ from h,Measure.map_map (cut_meas T) (input_meas (start_meas p) b)]
  have hle : μ ≤ ν := (Measure.map_mono Measure.restrict_le_self hR).trans_eq H
  let w := μ.rnDeriv ν
  let v := w ∘ L
  have mw : Measurable w := Measure.measurable_rnDeriv μ ν
  have hv : Measurable[ℱ T] v := mw.comp hm
  have hb : v ≤ᵐ[P] 1 := ae_of_ae_map hL.aemeasurable (Measure.rnDeriv_le_one_of_le hle)
  refine ⟨v,hv,hb,?_⟩
  have he : ν.withDensity w = μ :=
    Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hle)
  have : IsFiniteMeasure (ν.withDensity w) := he.symm ▸ (inferInstance : IsFiniteMeasure μ)
  have : IsFiniteMeasure (P.withDensity (w ∘ Prod.fst ∘ pair T (U 0) B)) :=
    isFiniteMeasure_of_le _ (Immersion.density_le hb)
  have hu : MeasurableSet[ℱ T] univ := by let _ := ℱ T; exact .univ
  have hp := split (start_meas p) b hu
  rw [Measure.restrict_univ] at hp
  have e := weighted_pair (pair_meas (start_meas p) b T) hp mw
  have hf : Q.map (record (future T Y)) = P.map (record (future T B)) := by
    have hu' : MeasurableSet[𝒢 T] univ := by let _ := 𝒢 T; exact .univ
    have H' := past_law (later y T) (later b T) (A := univ) (D := univ)
      (by change MeasurableSet[𝒢 (T+0)] _; rwa [add_zero])
      (by change MeasurableSet[ℱ (T+0)] _; rwa [add_zero]) (by simp)
    simpa using H'
  have H' : (Q.restrict D).map (pair T W Y) = (P.withDensity v).map (pair T (U 0) B) := by
    rw [split hw y hd,hf]
    exact (congrArg (fun m => m.prod (P.map (record (future T B)))) he.symm).trans e.symm
  have K := congrArg (Measure.map (join T)) H'
  rw [Measure.map_map (join_meas T) (pair_meas hw y T),
    Measure.map_map (join_meas T) (pair_meas (start_meas p) b T),join_pair,join_pair] at K
  exact K

end FlagAreas.Strong
