module

public import FlagAreas.StrongAngle.Functional

/-! Strong radial and angular solutions with joint uniqueness in law. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongAngle

open ProbabilityTheory
open SkewProduct (together)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t : ℝ} [IsProbabilityMeasure P] {c : Rates n}

open StrongRadial (History lower)
variable {Γ : Type*} [m' : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 m'} {Y : Noise n Γ} {Z : ℝ → Γ → Coord n}
    {A : ℝ → Ω → State n} {D : ℝ → Γ → State n}


def joint (X : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) (x : Ω) :=
  ((fun t : ℝ≥0 => X t x),fun t : ℝ≥0 => A t x)

structure Solution (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (X : ℝ → Ω → Coord n)
    (B : Noise n Ω) (c : Rates n) (A : ℝ → Ω → State n) : Prop where
  radial : StrongRadial.Solution P ℱ X B c
  angular : Equation P ℱ X B A

omit [IsProbabilityMeasure P] in
theorem Solution.meas (p : Solution P ℱ X B c A) : Measurable (joint X A) :=
  (pack_meas p.radial).fst.prodMk (Measurable.of_eval fun t =>
    (p.angular.seen t).mono (ℱ.le _) le_rfl)

theorem Solution.law (p : Solution P ℱ X B c A) (q : Solution Q 𝒢 Z Y c D)
    (init : Q.map (Z 0) = P.map (X 0)) :
    Q.map (joint Z D) = P.map (joint X A) := by
  obtain ⟨a,h,e⟩ := transfer p.radial q.radial init p.angular
  have K := unique h q.angular
  let F := fun z : Data n => (z.1,fun t : ℝ≥0 => angle a t z)
  have mf : Measurable F := measurable_fst.prodMk (Measurable.of_eval fun t => angle_meas a t)
  have H := congrArg (Measure.map F) (pack_law p.radial q.radial init)
  rw [Measure.map_map mf (pack_meas q.radial),Measure.map_map mf (pack_meas p.radial)] at H
  refine Eq.trans (Measure.map_congr ?_) (H.trans (Measure.map_congr ?_))
  · filter_upwards [K] with x hx
    exact Prod.ext rfl (funext fun t => (hx t t.coe_nonneg).symm)
  filter_upwards [e] with x hx
  exact Prod.ext rfl (funext fun t => hx t t.coe_nonneg)

theorem pathwise {V : ℝ → Ω → Coord n} {C : ℝ → Ω → State n}
    (p : Solution P ℱ X B c A) (q : Solution P ℱ V B c C)
    (init : X 0 =ᵐ[P] V 0) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → X t x = V t x ∧ A t x = C t x := by
  have H := StrongRadial.pathwise p.radial q.radial init (fun _ _ _ _ _ => EventuallyEq.rfl)
  have h : Equation P ℱ X B C := by
    refine ⟨q.angular.seen,q.angular.paths,?_⟩
    intro k t ht M
    refine TendstoInMeasure.congr_left (fun N => ?_) (q.angular.angular k t ht M)
    filter_upwards [H] with x hx
    exact congrArg (sums k M N) (Prod.ext (funext fun s => (hx s s.coe_nonneg).symm) rfl)
  filter_upwards [H,unique p.angular h] with x hx he t ht
  exact ⟨hx t ht,he t ht⟩

theorem angular [NeZero n] (p : StrongRadial.Solution P ℱ X B (off n))
    (hi : ∀ᵐ x ∂P, Dirichlet.inside (X 0 x)) : ∃ A, Equation P ℱ X B A := by
  obtain ⟨U,Y,_,q,_,h,e⟩ := StrongRadial.reference_polar 0 p.initial_meas hi p.brownian
  obtain ⟨a,H,_⟩ := transfer (StrongRadial.of_polar q h) p
    (Measure.map_congr e.symm) (of_polar q h)
  exact ⟨_,H⟩

theorem horizontal [NeZero n] {W : Ω → Coord n} (hw : Measurable[ℱ 0] W)
    (hi : ∀ᵐ x ∂P, Dirichlet.inside (W x)) (b : Brownian P ℱ B (off n)) :
    ∃ X A, Solution P ℱ X B (off n) A ∧ X 0 =ᵐ[P] W := by
  obtain ⟨X,p,hx,_⟩ := StrongRadial.horizontal hw hi b
  obtain ⟨A,h⟩ := angular p (by filter_upwards [hx,hi] with x he h; rwa [he])
  exact ⟨X,A,⟨p,h⟩,hx⟩

end FlagAreas.StrongAngle
