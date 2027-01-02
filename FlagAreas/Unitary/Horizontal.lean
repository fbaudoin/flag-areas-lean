module

public import FlagAreas.Unitary.Problem
public import FlagAreas.Unitary.Laplacian
public import FlagAreas.Area.Vertical
public import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! Splitting the unitary Laplacian into horizontal and angular derivatives. -/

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

def rotate (U : Frame n) (i : Fin n) (t : ℝ) :=
  exponential U (basisVector (i,i)) ((Real.sqrt 2)⁻¹ * t)

theorem rotate_entry (U : Frame n) (i r j : Fin n) (t : ℝ) :
    rotate U i t r j = if i = j then U r j * Complex.exp (t * Complex.I) else U r j := by
  change flow U (direction i i) _ r j = _
  rw [show direction i i = Geometry.vertical i by simp [direction],Area.vertical_entry]
  by_cases h : i = j
  · have H : (Real.sqrt 2)⁻¹ * t * Real.sqrt 2 = t := by
      have : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
    simp [Area.speed,h,H]
  simp [Area.speed,h]

def horizontalLap (f : Frame n → ℂ) (U : Frame n) :=
  ∑ i, ∑ j, deriv (deriv (f ∘ exponential U (generator i j))) 0

def angularLap (f : Frame n → ℂ) (U : Frame n) :=
  ∑ i, deriv (deriv (f ∘ rotate U i)) 0

theorem second_scale (g : ℝ → ℂ) (a : ℝ) :
    deriv (deriv (fun t => g (a*t))) 0 = (a^2) • deriv (deriv g) 0 := by
  have E : deriv (fun t => g (a*t)) = a • (fun t => deriv g (a*t)) :=
    funext (deriv_comp_mul_left a g)
  rw [E,deriv_const_smul_field,deriv_comp_mul_left,mul_zero,smul_smul,sq]

theorem diagonal_second (f : Frame n → ℂ) (U : Frame n) (i : Fin n) :
    deriv (deriv (f ∘ exponential U (basisVector (i,i)))) 0 =
      2 * deriv (deriv (f ∘ rotate U i)) 0 := by
  let g := f ∘ exponential U (basisVector (i,i))
  change deriv (deriv g) 0 = 2 * deriv (deriv (fun t => g ((Real.sqrt 2)⁻¹ * t))) 0
  rw [second_scale,inv_pow,Real.sq_sqrt (by norm_num),Complex.real_smul]
  push_cast
  ring

theorem diagonal_zero (f : Frame n → ℂ) (U : Frame n) (i : Fin n) :
    deriv (deriv (f ∘ exponential U (generator i i))) 0 = 0 := by
  have e : exponential U (generator i i) = fun _ => U := by
    funext t
    apply Subtype.ext
    change flow U (horizontalDir i i) t = _
    simp [horizontalDir,flow]
  rw [e]
  simp [Function.comp_def]

theorem horizontal_split (f : Frame n → ℂ) (U : Frame n) :
    horizontalLap f U = traceLap f U - 2 * angularLap f U := by
  rw [eq_sub_iff_add_eq,horizontalLap,traceLap,Fintype.sum_prod_type,angularLap,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),diagonal_zero,add_zero,
    ← diagonal_second]
  conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have e : generator i j = basisVector (i,j) :=
    Subtype.ext (by simp [generator,basisVector,horizontalDir,(Finset.mem_erase.mp hj).1.symm])
  rw [e]

theorem horizontal_matrix (F : Mat n → ℂ) (U : Frame n) :
    horizontalLap (F ∘ matrix) U / 2 = matrixOperator horizontalDir F U := rfl


theorem rotate_flag (U : Frame n) (i : Fin n) (t : ℝ) :
    flag (rotate U i t) = flag U := by
  apply diagonal_flag (fun j => if i = j then Complex.exp (t * Complex.I) else 1)
  ext r j
  rw [rotate_entry,Matrix.mul_diagonal]
  split <;> simp

theorem horizontal_lift (f : FullFlag n → ℂ) (h : ContMDiff K 𝓘(ℝ, ℂ) 2 f) (U : Frame n) :
    horizontalLap (f ∘ flag) U = (Atlas.extrinsic h).laplacian (flag U) := by
  rw [horizontal_split,intertwining h]
  have H (i : Fin n) : (f ∘ flag) ∘ rotate U i = fun _ => f (flag U) := by
    funext t
    simp [rotate_flag]
  simp [angularLap,H]

def HorizontalProblem (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (X : ℝ → Ω → Frame n) : Prop :=
  ∀ f : Frame n → ℂ, ContMDiff I 𝓘(ℝ, ℂ) 2 f →
    LocalTest P ℱ (fun t x => f (X t x)) (fun t x => horizontalLap f (X t x) / 2)

theorem horizontal_iff : HorizontalProblem P ℱ X ↔ MatrixProblem horizontalDir P ℱ X := by
  constructor
  · intro p F h
    have H := p (F ∘ matrix) (restrict h)
    simp_rw [horizontal_matrix] at H
    exact H
  · intro p f h
    obtain ⟨F,hF,hg⟩ := extend h
    have he : f = F ∘ matrix := funext fun U => (hg U).symm
    rw [he]
    simp_rw [horizontal_matrix]
    exact p F hF

theorem HorizontalProblem.project (h : HorizontalProblem P ℱ X) (p : ContinuousFrame P ℱ X) :
    Normal.Diffusion P ℱ (projection X) :=
  Normal.project p (horizontal_iff.mp h) (.inr rfl)

theorem HorizontalProblem.law [NeZero n] [IsProbabilityMeasure P]
    {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {ℱ' : Filtration ℝ≥0 m'} {Y : ℝ → Ω' → Frame n}
    (h : HorizontalProblem P ℱ X) (p : ContinuousFrame P ℱ X)
    (k : HorizontalProblem Q ℱ' Y) (q : ContinuousFrame Q ℱ' Y)
    (init : P.map (Uniqueness.readFrame X 0) = Q.map (Uniqueness.readFrame Y 0)) :
    P.map (Uniqueness.tracePath X) = Q.map (Uniqueness.tracePath Y) :=
  Uniqueness.law horizontalDir_skew p (horizontal_iff.mp h) q (horizontal_iff.mp k) init

end FlagAreas.Unitary
