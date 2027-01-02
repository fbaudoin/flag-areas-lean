module

public import FlagAreas.Speeds.Turn
public import FlagAreas.SkewProduct.RowLaw

/-! Independent column rotations of a horizontal solution, one column at a time. -/

open FlagAreas.Berger FlagAreas.Construction FlagAreas.SkewProduct
open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Speeds

open Uniqueness (Trace)
open ProbabilityTheory

universe u

section circle

variable {Γ : Type*} [m : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Γ → Frame 1} {a : ℝ}

def wrapped (a : ℝ) (B : ℝ≥0 → Noise → ℝ) (x : Noise) (t : ℝ≥0) : Row 1 :=
  fun _ => wave a (B t x)

theorem wrapped_meas (a : ℝ) {B : ℝ≥0 → Noise → ℝ} (hm : ∀ t, Measurable (B t)) :
    Measurable (wrapped a B) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
    (wave_cont _).measurable.comp (hm _)

omit [IsProbabilityMeasure Q] in
theorem circle_model (p : ContinuousFrame Q ℱ U)
    (q : MatrixProblem (speedDir (fun _ => a)) Q ℱ U) : Model a Q ℱ U := by
  have H : flipPath U = U := by
    funext t y
    apply Subtype.ext
    ext i j
    rw [Subsingleton.elim i j]
    rfl
  exact ⟨p,by rw [H]; exact q⟩

theorem wrapped_law (p : ContinuousFrame Q ℱ U)
    (q : MatrixProblem (speedDir (fun _ => a)) Q ℱ U)
    (hi : ∀ᵐ y ∂Q, U 0 y = 1) {B : ℝ≥0 → Noise → ℝ}
    (h : IsBrownianReal B wiener) (hm : ∀ t, Measurable (B t)) :
    wiener.map (wrapped a B) = Q.map (tracePath (rowPath U 0)) := by
  have H := fixed_problem.rotated h.toIsPreBrownianReal hm
    (by ring : a ^ 2 = 0^2 + a ^ 2)
  have he : point.map (SkewProduct.fixed 0) = Q.map (rowPath U 0 0) := by
    have E : rowPath U 0 0 =ᵐ[Q] fun _ => (1 : Row 1) := by
      filter_upwards [hi] with y hy
      funext j
      rw [Subsingleton.elim j 0]
      simp [rowPath,hy]
    rw [Measure.map_congr E]
    unfold SkewProduct.fixed
    simp
  have K := H.law ((circle_model p q).diffusion 0).toMoments
    ((rotate_initial h.toIsPreBrownianReal (fixed_problem.meas le_rfl)).trans he)
  have E : tracePath (Berger.rotate SkewProduct.fixed B a) =
      wrapped a B ∘ (Prod.snd : Unit × Noise → Noise) := by
    funext z t j
    simp [tracePath,Berger.rotate,SkewProduct.fixed,wrapped]
  rw [E,← Measure.map_map (wrapped_meas a hm) measurable_snd,Measure.map_snd_prod,
    measure_univ,one_smul] at K
  exact K

end circle

variable {n : ℕ} {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {S : Finset (Fin n)} {i : Fin n}
    {B : ℝ≥0 → Noise → ℝ} {c : Coord n}

def stage (c : Coord n) (S : Finset (Fin n)) (U : ℝ → Ω → Frame n) (B : ℝ≥0 → Noise → ℝ)
    (z : Ω × Inputs n) : Trace n :=
  fun t r j => U t z.1 r j * (if j ∈ S then wave (c j) (B t (z.2 j)) else 1)

omit [IsProbabilityMeasure P] in
theorem stage_meas (p : ContinuousFrame P ℱ U) (hm : ∀ t, Measurable (B t)) :
    Measurable (stage c S U B) := by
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
    (P.prod (copies n wiener)).map (stage c (Insert.insert i S) U B) =
    (((P.prod (copies n wiener)).map (stage c S U B)).prod
      (wiener.map (wrapped (c i) B))).map (SkewProduct.join i) := by
  have h := refresh_pair (Q := wiener) P i
  have mb := wrapped_meas (c i) hm
  rw [Measure.map_prod_map _ _ (stage_meas p hm) mb,Measure.map_map (join_meas _)
    ((stage_meas p hm).prodMap mb)]
  refine Eq.trans (congrArg (Measure.map (stage c (Insert.insert i S) U B)) h.map_eq.symm) ?_
  rw [Measure.map_map (stage_meas p hm) h.measurable]
  congr 1
  funext z t r j
  by_cases hj : i = j
  · subst j
    simp [stage,refresh,SkewProduct.join,hi,wrapped]
  · simp [stage,refresh,SkewProduct.join,hj,Ne.symm hj]

omit [IsProbabilityMeasure P] in
theorem stage_empty (p : ContinuousFrame P ℱ U) (c : Coord n) (B : ℝ≥0 → Noise → ℝ) :
    (P.prod (copies n wiener)).map (stage c ∅ U B) = P.map (Uniqueness.tracePath U) := by
  have H : stage c ∅ U B = Uniqueness.tracePath U ∘ Prod.fst := by
    funext z t r j
    simp [stage,Uniqueness.tracePath,Uniqueness.readFrame]
  rw [H,← Measure.map_map (Uniqueness.trace_meas p) measurable_fst,
    Measure.map_fst_prod,measure_univ,one_smul]

/-- A continuous solution with the listed speeds and with the law of the
independently rotated horizontal process. -/
theorem stage_solution (p : ContinuousFrame P ℱ U) (hp : MatrixProblem horizontalDir P ℱ U)
    (hu : ∀ x, ContinuousOn (fun t => U t x) (Ici 0))
    (h : IsBrownianReal B wiener) (hm : ∀ t, Measurable (B t)) (c : Coord n)
    (S : Finset (Fin n)) :
    ∃ (Γ : Type u) (_ : MeasurableSpace Γ) (Q : Measure Γ) (_ : IsProbabilityMeasure Q)
      (𝒢 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Γ)) (Y : ℝ → Γ → Frame n),
      ContinuousFrame Q 𝒢 Y ∧
      MatrixProblem (speedDir (fun j => if j ∈ S then c j else 0)) Q 𝒢 Y ∧
      (∀ y, ContinuousOn (fun t => Y t y) (Ici 0)) ∧
      (P.prod (copies n wiener)).map (stage c S U B) = Q.map (Uniqueness.tracePath Y) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Ω,m,P,inferInstance,ℱ,U,p,?_,hu,stage_empty p c B⟩
    have e : (fun j : Fin n => if j ∈ (∅ : Finset (Fin n)) then c j else 0) = 0 := by
      funext j
      simp
    rw [e,speed_zero]
    exact hp
  | @insert i S hi ih =>
    obtain ⟨Γ,k,Q,hQ,𝒢,Y,a,ha,ca,e⟩ := ih
    obtain ⟨K,V,b,v0,hb,cb⟩ :=
      matrix_solution_continuous (1 : Frame 1) (speed_skew (fun _ => c i))
    refine ⟨Γ × Sample 1,inferInstance,Q.prod (K : Measure (Sample 1)),inferInstance,
      together 𝒢 _,turned i Y V,turned_cont a b,?_,turned_paths i ca cb,?_⟩
    · have E : (fun j => if j ∈ Insert.insert i S then c j else 0) =
          Function.update (fun j => if j ∈ S then c j else 0) i (c i) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp
        · simp [Finset.mem_insert,hj]
      rw [E]
      exact speed_turned a b ca cb ha hb (by simp [hi])
    · rw [stage_step p hm hi,e,wrapped_law b hb v0 h hm,join_law a b]

/-- Rotate each column by its own path. -/
def combine (c : Coord n) (z : Trace n × Inputs n) : Trace n :=
  fun t r j => z.1 t r j * wave (c j) (z.2 j t)

theorem combine_meas (c : Coord n) : Measurable (combine c) := by
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro r
  apply Measurable.of_eval
  intro j
  have a : Measurable (fun z : Trace n × Inputs n => z.1 t r j) := by fun_prop
  have b : Measurable (fun z : Trace n × Inputs n => z.2 j t) := by fun_prop
  exact a.mul ((wave_cont _).measurable.comp b)

omit [IsProbabilityMeasure P] in
theorem stage_combine (p : ContinuousFrame P ℱ U) (hm : ∀ t, Measurable (B t)) (c : Coord n) :
    (P.prod (copies n wiener)).map (stage c Finset.univ U B) =
      ((P.map (Uniqueness.tracePath U)).prod
        ((copies n wiener).map (fun x i => realPath B (x i)))).map (combine c) := by
  have mb : Measurable (fun x : Inputs n => fun i => realPath B (x i)) :=
    Measurable.of_eval fun i => (realPath_meas hm).comp (measurable_pi_apply i)
  rw [Measure.map_prod_map _ _ (Uniqueness.trace_meas p) mb,
    Measure.map_map (combine_meas c) ((Uniqueness.trace_meas p).prodMap mb)]
  congr 1
  funext z t r j
  simp [stage,combine,realPath,Uniqueness.tracePath,Uniqueness.readFrame]

open Mixture in
open scoped FlagAreas.Normal in
/-- A solution with speeds c whose path law combines the law of any horizontal
motion with independent Brownian rotations. The initial frame may be random. -/
theorem speed_solution [NeZero n] (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem horizontalDir P ℱ U)
    (h : IsBrownianReal B wiener) (hm : ∀ t, Measurable (B t)) (c : Coord n) :
    ∃ (Γ : Type) (_ : MeasurableSpace Γ) (Q : Measure Γ) (_ : IsProbabilityMeasure Q)
      (𝒢 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Γ)) (Y : ℝ → Γ → Frame n),
      ContinuousFrame Q 𝒢 Y ∧ MatrixProblem (speedDir c) Q 𝒢 Y ∧
      (∀ y, ContinuousOn (fun t => Y t y) (Ici 0)) ∧
      ((P.map (Uniqueness.tracePath U)).prod
        ((copies n wiener).map (fun x i => realPath B (x i)))).map (combine c) =
        Q.map (Uniqueness.tracePath Y) := by
  let μ := P.map (U 0)
  have h0 := Normal.observed p le_rfl
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff h0.aemeasurable).mpr inferInstance
  obtain ⟨R,T,q,i0,hq,hc⟩ := matrix_solution_continuous (1 : Frame n) horizontalDir_skew
  have g := motion_cont μ q
  have gp := motion_problem μ q hq hc
  have H := congrArg (Measure.map Symmetry.entries) (motion_initial (μ := μ) i0)
  rw [Measure.map_map (Normal.entry_embedding n).measurable (Normal.observed g le_rfl)] at H
  have e := Uniqueness.law horizontalDir_skew p hp g gp
    ((Measure.map_map (Normal.entry_embedding n).measurable h0).symm.trans H.symm)
  obtain ⟨Γ,k,Q,hQ,𝒢,Y,a,ha,ca,E⟩ := stage_solution g gp
    (fun z => continuousOn_const.mul (hc z.2)) h hm c Finset.univ
  refine ⟨Γ,k,Q,hQ,𝒢,Y,a,by simpa using ha,ca,?_⟩
  rw [e,← stage_combine g hm c,E]

end FlagAreas.Speeds
