module

public import FlagAreas.SkewProduct.Fair
public import FlagAreas.SkewProduct.Refresh

/-! Growth of the rotated set of columns on a product of Wiener spaces. -/

open FlagAreas.Berger FlagAreas.Construction
open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.SkewProduct

variable {n : ℕ}


open Uniqueness (Trace)
open ProbabilityTheory

variable {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 m} {𝒢 : Filtration ℝ≥0 k}
    {U : ℝ → Ω → Frame n} {V : ℝ → Γ → Frame 1}
    {S : Finset (Fin n)} {i : Fin n} {B : ℝ≥0 → Noise → ℝ}

abbrev Inputs (n : ℕ) := Fin n → Noise

def stage (S : Finset (Fin n)) (U : ℝ → Ω → Frame n) (B : ℝ≥0 → Noise → ℝ)
    (z : Ω × Inputs n) : Trace n :=
  fun t r j => U t z.1 r j * (if j ∈ S then wave (Real.sqrt 2) (B t (z.2 j)) else 1)

def join (i : Fin n) (x : Trace n × (ℝ≥0 → Row 1)) : Trace n :=
  fun t r j => x.1 t r j * (if i = j then x.2 t 0 else 1)

theorem join_meas (i : Fin n) : Measurable (join i) := by
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro r
  apply Measurable.of_eval
  intro j
  by_cases h : i = j <;> simp [join,h] <;> fun_prop

omit [IsProbabilityMeasure P] in
theorem stage_meas (p : ContinuousFrame P ℱ U) (hm : ∀ t, Measurable (B t)) :
    Measurable (stage S U B) := by
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro r
  apply Measurable.of_eval
  intro j
  have H := (p.entry t r j).mono (ℱ.le _) le_rfl
  by_cases h : j ∈ S
  · simp only [stage,h,ite_true]
    exact (H.comp measurable_fst).mul ((wave_cont _).measurable.comp
      ((hm _).comp ((measurable_pi_apply j).comp measurable_snd)))
  · simp only [stage,h,ite_false,mul_one]
    exact H.comp measurable_fst

theorem stage_step (p : ContinuousFrame P ℱ U) (hm : ∀ t, Measurable (B t)) (hi : i ∉ S) :
    (P.prod (copies n wiener)).map (stage (Insert.insert i S) U B) =
    (((P.prod (copies n wiener)).map (stage S U B)).prod
      (wiener.map (wrapped B))).map (join i) := by
  have h := refresh_pair (Q := wiener) P i
  have mb : Measurable (wrapped B) := Measurable.of_eval fun t =>
    Measurable.of_eval fun _ => (wave_cont _).measurable.comp (hm _)
  rw [Measure.map_prod_map _ _ (stage_meas p hm) mb,Measure.map_map (join_meas _)
    ((stage_meas p hm).prodMap mb)]
  refine Eq.trans (congrArg (Measure.map (stage (Insert.insert i S) U B)) h.map_eq.symm) ?_
  rw [Measure.map_map (stage_meas p hm) h.measurable]
  congr 1
  funext z t r j
  by_cases hj : i = j
  · subst j
    simp [stage,refresh,join,hi,wrapped]
  · simp [stage,refresh,join,hj,Ne.symm hj]

omit [IsProbabilityMeasure P] in
theorem join_law (p : ContinuousFrame P ℱ U) (q : ContinuousFrame Q 𝒢 V) (i : Fin n) :
    ((P.map (Uniqueness.tracePath U)).prod (Q.map (tracePath (rowPath V 0)))).map (join i) =
    (P.prod Q).map (Uniqueness.tracePath (turned i U V)) := by
  have H := Uniqueness.trace_meas p
  have K : Measurable (tracePath (rowPath V 0)) := Measurable.of_eval fun t =>
    Measurable.of_eval fun j => (q.entry t 0 j).mono (𝒢.le _) le_rfl
  rw [Measure.map_prod_map _ _ H K,Measure.map_map (join_meas _) (H.prodMap K)]
  congr 1
  funext z t r j
  exact (turn_entry i (U t z.1) (V t z.2) r j).symm

omit [IsProbabilityMeasure P] in
theorem stage_empty (p : ContinuousFrame P ℱ U) (B : ℝ≥0 → Noise → ℝ) :
    (P.prod (copies n wiener)).map (stage ∅ U B) = P.map (Uniqueness.tracePath U) := by
  have H : stage ∅ U B = Uniqueness.tracePath U ∘ Prod.fst := by
    funext z t r j
    simp [stage,Uniqueness.tracePath,Uniqueness.readFrame]
  rw [H,← Measure.map_map (Uniqueness.trace_meas p) measurable_fst,
    Measure.map_fst_prod,measure_univ,one_smul]

theorem partial_skew (S : Finset (Fin n)) (i j : Fin n) : Skew (partialDir S i j) := by
  unfold partialDir
  split
  · exact direction_skew i j
  · exact horizontalDir_skew i j

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem turned_initial {W : Frame n} (i : Fin n) (hu : ∀ᵐ x ∂P, U 0 x = W)
    (hv : ∀ᵐ y ∂Q, V 0 y = 1) :
    ∀ᵐ z ∂P.prod Q, turned i U V 0 z = W := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
    Measure.quasiMeasurePreserving_snd.ae hv] with z hx hy
  exact (show turn i (U 0 z.1) (V 0 z.2) = W by rw [hx,hy,turn_one])

variable [NeZero n] {W : Frame n}

theorem stage_law (p : ContinuousFrame P ℱ U) (hp : MatrixProblem horizontalDir P ℱ U)
    (hu : ∀ᵐ x ∂P, U 0 x = W) (h : IsBrownianReal B wiener) (hm : ∀ t, Measurable (B t))
    (S : Finset (Fin n)) :
    ∀ (R : ProbabilityMeasure (Sample n))
      (𝒜 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Sample n)))
      (X : ℝ → Sample n → Frame n), ContinuousFrame R 𝒜 X →
      MatrixProblem (partialDir S) R 𝒜 X → (∀ᵐ y ∂(R : Measure (Sample n)), X 0 y = W) →
      (P.prod (copies n wiener)).map (stage S U B) =
        (R : Measure (Sample n)).map (Uniqueness.tracePath X) := by
  induction S using Finset.induction_on with
  | empty =>
    intro R 𝒜 X q hq hx
    rw [partial_empty] at hq
    rw [stage_empty p B]
    exact Uniqueness.deterministic_law horizontalDir_skew p hp q hq hu hx
  | @insert i S hi ih =>
    intro R 𝒜 X q hq hx
    obtain ⟨L,Y,a,y0,ha,ca⟩ := matrix_solution_continuous W (partial_skew S)
    obtain ⟨K,V,b,v0,hb,cb⟩ := matrix_solution_continuous (1 : Frame 1) direction_skew
    rw [stage_step p hm hi,ih L _ Y a ha y0,wrapped_law b hb v0 h hm,join_law a b]
    exact Uniqueness.deterministic_law (partial_skew _) (turned_cont a b)
      (turned_problem a b ca cb ha hb hi) q hq (turned_initial i y0 v0) hx

/-- An independent family of Brownian column rotations of the horizontal
solution has the full unitary path law. -/
theorem unitary_law {X : ℝ → Γ → Frame n}
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem horizontalDir P ℱ U)
    (q : ContinuousFrame Q 𝒢 X) (hq : MatrixProblem direction Q 𝒢 X)
    (hu : ∀ᵐ x ∂P, U 0 x = W) (hx : ∀ᵐ y ∂Q, X 0 y = W)
    (h : IsBrownianReal B wiener) (hm : ∀ t, Measurable (B t)) :
    (P.prod (copies n wiener)).map (stage Finset.univ U B) =
      Q.map (Uniqueness.tracePath X) := by
  obtain ⟨L,Y,a,y0,ha⟩ := matrix_solution W direction_skew
  exact (stage_law p hp hu h hm Finset.univ L _ Y a (by rw [partial_full]; exact ha) y0).trans
    (Uniqueness.deterministic_law direction_skew a ha q hq y0 hx)

end FlagAreas.SkewProduct
