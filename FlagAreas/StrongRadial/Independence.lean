module

public import FlagAreas.StrongRadial.Split
public import FlagAreas.Immersion.System

/-! Independence of the radial history and the angular Brownian drivers. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongRadial

open ProbabilityTheory
open SkewProduct (together)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t : ℝ} [IsProbabilityMeasure P] {c : Rates n}


variable {Γ : Type*} [m' : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 m'} {Y : Noise n Γ} {W : Ω → Coord n} {V : Γ → Coord n}

open Strong (record read past_law)

theorem data_law (b : Brownian P ℱ B c) (y : Brownian Q 𝒢 Y c)
    (hw : Measurable[ℱ 0] W) (hv : Measurable[𝒢 0] V)
    (init : Q.map V = P.map W) :
    Q.map (fun x => (V x, record Y x)) = P.map (fun x => (W x, record B x)) := by
  have hm : Measurable (record B) := Measurable.of_eval fun s => read b s.coe_nonneg
  have hn : Measurable (record Y) := Measurable.of_eval fun s => read y s.coe_nonneg
  have mw := hw.mono (ℱ.le _) le_rfl
  have mv := hv.mono (𝒢.le _) le_rfl
  apply Measure.ext_prod
  intro E F hE hF
  rw [Measure.map_apply (mv.prodMk hn) (hE.prod hF),
    Measure.map_apply (mw.prodMk hm) (hE.prod hF)]
  have he := congrArg (fun μ : Measure (Coord n) => μ E) init
  rw [Measure.map_apply mv hE,Measure.map_apply mw hE] at he
  have H := congrArg (fun μ : Measure (ℝ≥0 → Vector n) => μ F)
    (past_law y b (hv hE) (hw hE) he)
  rw [Measure.map_apply hn hF,Measure.map_apply hm hF,Measure.restrict_apply (hn hF),
    Measure.restrict_apply (hm hF),inter_comm,inter_comm _ (W ⁻¹' E)] at H
  exact H

abbrev History (n : ℕ) := ℝ≥0 → Vector n

def lower (B : Noise n Ω) (x : Ω) : History n :=
  fun t i => if i.1 < i.2 then 0 else B i.1 i.2 t x

def divide (z : Input n) : Input n × History n :=
  ((z.1,fun t i => if i.1 < i.2 then z.2 t i else 0),
    fun t i => if i.1 < i.2 then 0 else z.2 t i)

theorem divide_meas : Measurable (divide (n := n)) := by
  refine (measurable_fst.prodMk (Measurable.of_eval fun t => Measurable.of_eval fun i => ?_)).prodMk
    (Measurable.of_eval fun t => Measurable.of_eval fun i => ?_)
  all_goals
    have H : Measurable (fun z : Input n => z.2 t i) := (measurable_pi_apply i).comp ((measurable_pi_apply t).comp measurable_snd)
    by_cases h : i.1 < i.2 <;> simp only [h,↓reduceIte] <;> first | exact H | exact measurable_const

theorem independent (b : Brownian P ℱ B c) (hw : Measurable[ℱ 0] W) :
    IndepFun (input W B) (lower B) P := by
  have hv : Measurable[together ℱ ℱ 0] (W ∘ Prod.fst : Ω × Ω → Coord n) := by
    let _ := ℱ 0
    exact hw.comp measurable_fst
  have mw := hw.mono (ℱ.le _) le_rfl
  have init : (P.prod P).map (W ∘ Prod.fst) = P.map W := by
    rw [← Measure.map_map mw measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  have H := data_law b (split_brownian b) hw hv init
  have me : Measurable (record B) := Measurable.of_eval fun s => read b s.coe_nonneg
  have mf : Measurable (record (split B)) :=
    Measurable.of_eval fun s => read (split_brownian b) s.coe_nonneg
  have ml : Measurable (lower B) := (divide_meas.comp (mw.prodMk me)).snd
  rw [indepFun_iff_map_prod_eq_prod_map_map (input_meas hw b).aemeasurable ml.aemeasurable,
    Measure.map_prod_map _ _ (input_meas hw b) ml]
  have eq := congrArg (Measure.map divide) H
  rw [Measure.map_map divide_meas ((mw.comp measurable_fst).prodMk mf),
    Measure.map_map divide_meas (mw.prodMk me)] at eq
  refine eq.symm.trans (congrArg (fun f => (P.prod P).map f) ?_)
  funext z
  refine Prod.ext (Prod.ext rfl ?_) ?_ <;> funext t i <;>
    by_cases h : i.1 < i.2 <;>
    simp [divide,record,Strong.values,input,lower,split,h]


theorem Solution.independent (p : Solution P ℱ X B c) :
    IndepFun (fun ω (t : ℝ≥0) => X t ω) (lower B) P := by
  obtain ⟨f,hf,he⟩ := solution_map p
  let F := fun (z : Input n) (t : ℝ≥0) => f t (stop (t:ℝ).toNNReal z)
  have mf : Measurable F := Measurable.of_eval fun t => (hf t).comp (cut_meas _)
  have h := StrongRadial.independent p.brownian p.initial_meas
  refine (h.comp mf measurable_id).congr ?_ EventuallyEq.rfl
  filter_upwards [he] with x hx
  exact funext fun t => (hx t t.coe_nonneg).symm

theorem flag_independent {Z : ℝ → Ω → FullFlag n} {A : ℝ → Ω → State n}
    {U : ℝ → Ω → Frame n} {D : Noise n Ω} {r : Fin n}
    (h : Immersion.System P ℱ r Z A U D B) :
    IndepFun (fun ω (t : ℝ≥0) => flagWeights Z r t ω) (lower B) P := by
  refine (of_polar h.matrix.continuous h.polar).independent.congr ?_ EventuallyEq.rfl
  filter_upwards [h.lift] with x hx
  funext t
  rw [flagWeights,← (hx t t.coe_nonneg).2.1,Geometry.projection,flag_weights]
  rfl

end FlagAreas.StrongRadial
