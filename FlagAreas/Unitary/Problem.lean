module

public import FlagAreas.Construction.Solution
public import FlagAreas.Uniqueness.Cylinder
public import FlagAreas.Unitary.Tests
public import FlagAreas.Unitary.Geodesic
public import FlagAreas.Unitary.Metric

/-! Intrinsic unitary diffusion using the orthonormal geodesic trace. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold

@[expose] public noncomputable section

namespace FlagAreas.Unitary

variable {n : ℕ} {A B : Mat n} {U V : Frame n}
open Atlas (straighten patch straighten_skew straighten_smooth straighten_deriv
  patch_apply straighten_zero inverse_smooth inverse_zero origin_target origin)

variable {x : Lie n}

local notation "I" => 𝓘(ℝ, Lie n)
local notation "J" => 𝓘(ℝ, Mat n)
local notation "K" => 𝓘(ℝ, Atlas.Space n)
attribute [local instance high] Riemann.matrixTopology


open Bundle MeasureTheory
open scoped NNReal
attribute [local instance] tanNormable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Frame n}

def basisVector (p : Fin n × Fin n) : Lie n := ⟨direction p.1 p.2,direction_skew _ _⟩

def axesU (U : Frame n) (p : Fin n × Fin n) : Tangent U :=
  (body U).symm (basisVector p)

theorem orthonormal (U : Frame n) : Orthonormal ℝ (axesU U) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp [axesU,inner_eq,pairing,basisVector,metric_direction]

theorem span (U : Frame n) :
    Submodule.span ℝ (Set.range (axesU U)) = ⊤ := by
  apply (orthonormal U).linearIndependent.span_eq_top_of_card_eq_finrank'
  rw [Fintype.card_prod,Fintype.card_fin,← sq,← dimension]
  exact (body U).toLinearEquiv.finrank_eq.symm

theorem initial_velocity (U : Frame n) (p : Fin n × Fin n) :
    deriv (matrix ∘ exponential U (basisVector p)) 0 = velocity U (axesU U p) := by
  simp only [exponential_deriv,flow_zero,velocity_eq,axesU,ContinuousLinearEquiv.apply_symm_apply]

def traceLap (f : Frame n → ℂ) (U : Frame n) :=
  ∑ p, deriv (deriv (f ∘ exponential U (basisVector p))) 0

def Problem (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (X : ℝ → Ω → Frame n) : Prop :=
  ∀ f : Frame n → ℂ, ContMDiff I 𝓘(ℝ, ℂ) 2 f →
    LocalTest P ℱ (fun t x => f (X t x)) (fun t x => traceLap f (X t x) / 2)

theorem traceLap_matrix (F : Mat n → ℂ) (U : Frame n) :
    traceLap (F ∘ matrix) U / 2 = matrixOperator direction F U := by
  rw [traceLap,Fintype.sum_prod_type]
  rfl

theorem problem_iff : Problem P ℱ X ↔ MatrixProblem direction P ℱ X := by
  constructor
  · intro p F h
    have H := p (F ∘ matrix) (restrict h)
    simp_rw [traceLap_matrix] at H
    exact H
  · intro p f h
    obtain ⟨F,hF,hg⟩ := extend h
    have he : f = F ∘ matrix := funext fun U => (hg U).symm
    rw [he]
    simp_rw [traceLap_matrix]
    exact p F hF


theorem intertwining {f : FullFlag n → ℂ} (h : ContMDiff K 𝓘(ℝ, ℂ) 2 f) (U : Frame n) :
    traceLap (f ∘ flag) U = (Atlas.extrinsic h).laplacian (flag U) := by
  let k := Atlas.extrinsic h
  have E : f ∘ flag = k.extensor ∘ matrix := funext fun V => (k.eval V).symm
  rw [E,k.lap_of_extension k.eval U,← traceLap_matrix]
  ring

theorem Problem.project (h : Problem P ℱ X) (p : ContinuousFrame P ℱ X) :
    Normal.Diffusion P ℱ (projection X) :=
  Normal.project p (problem_iff.mp h) (.inl rfl)


open Construction Uniqueness

theorem brownian [NeZero n] (V : Frame n) :
    ∃ (R : ProbabilityMeasure (Sample n)) (Y : ℝ → Sample n → Frame n),
      ContinuousFrame (R : Measure (Sample n)) (history (R : Measure (Sample n))) Y ∧
      (∀ᵐ z ∂(R : Measure (Sample n)), Y 0 z = V) ∧
      Problem (R : Measure (Sample n)) (history (R : Measure (Sample n))) Y ∧
      Normal.Diffusion (R : Measure (Sample n)) (history (R : Measure (Sample n))) (projection Y) := by
  obtain ⟨R,Y,p,h0,h,_⟩ := matrix_solution_continuous V direction_skew
  have H := problem_iff.mpr h
  exact ⟨R,Y,p,h0,H,H.project p⟩

theorem Problem.law [NeZero n] [IsProbabilityMeasure P]
    {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {ℱ' : Filtration ℝ≥0 m'} {Y : ℝ → Ω' → Frame n}
    (h : Problem P ℱ X) (p : ContinuousFrame P ℱ X)
    (k : Problem Q ℱ' Y) (q : ContinuousFrame Q ℱ' Y)
    (init : P.map (readFrame X 0) = Q.map (readFrame Y 0)) :
    P.map (tracePath X) = Q.map (tracePath Y) :=
  Uniqueness.law direction_skew p (problem_iff.mp h) q (problem_iff.mp k) init

end FlagAreas.Unitary
