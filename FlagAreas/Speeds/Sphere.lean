module

public import FlagAreas.Speeds.Motion

/-! The sphere-valued diffusion with a separate rotation speed in each coordinate. -/

open Filter Topology MeasureTheory Set Matrix Complex
open FlagAreas.Geometry FlagAreas.SkewProduct
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Speeds

variable {n : ℕ} {f : Row n → ℂ}

/-- Rotate one coordinate by the angle s. -/
def turnAt (i : Fin n) (z : Row n) (s : ℝ) : Row n :=
  fun j => if i = j then z j * cexp (↑s * I) else z j

/-- The square of the vector field that rotates coordinate i. -/
def torusSecond (i : Fin n) (f : Row n → ℂ) (z : Row n) : ℂ :=
  deriv (deriv (fun s => f (turnAt i z s))) 0

/-- Half the Laplacian of the Berger sphere at speed √2, plus the change of
the squared speed in each coordinate rotation. -/
def sphereGenerator (c : Coord n) (f : Row n → ℂ) (z : Row n) : ℂ :=
  Berger.generator (Real.sqrt 2) f z + ∑ i, ((c i:ℂ)^2 - 2) / 2 * torusSecond i f z

theorem vertical_row (U : Frame n) (r i : Fin n) (f : Row n → ℂ) :
    verticalPart i (fun M : Mat n => f (M r)) U = torusSecond i f (U r) := by
  have e (s : ℝ) : flow U (vertical i) s r = turnAt i (U r) (Real.sqrt 2 * s) := by
    funext j
    rw [Area.vertical_entry]
    by_cases h : i = j
    · subst j
      simp [turnAt,Area.speed,mul_comm]
    · simp [turnAt,Area.speed,h]
  unfold verticalPart
  simp_rw [e]
  rw [twice_scale (fun s => f (turnAt i (U r) s)) (Real.sqrt 2)]
  have h : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
    rw [← ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [h,torusSecond]
  ring

theorem unitary_speed : speedDir (fun _ : Fin n => Real.sqrt 2) = direction := by
  funext i j
  by_cases h : i = j
  · subst j
    simp [speedDir,direction,vertical]
  · simp [speedDir,h]

theorem speed_row (c : Coord n) (hf : ContDiff ℝ 2 f) (U : Frame n) (r : Fin n) :
    matrixOperator (speedDir c) (fun M : Mat n => f (M r)) U = sphereGenerator c f (U r) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)^2 / 2 = 1 := by
    rw [← ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have full := speed_op (fun _ : Fin n => Real.sqrt 2) (fun M : Mat n => f (M r)) U
  rw [unitary_speed] at full
  simp only [h2,one_mul] at full
  have E : (berger (Real.sqrt 2) : Angular n) = delta := by
    funext a b
    simp [berger,delta,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have row : matrixOperator direction (fun M : Mat n => f (M r)) U =
      Berger.generator (Real.sqrt 2) f (U r) :=
    Berger.row_generator _ U r _ (by rw [E]; exact unitary_data U r) hf.contDiffAt
  rw [speed_op,sphereGenerator,← row,full,add_assoc,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vertical_row]
  ring

theorem same_speed (b : ℝ) (hb : b = Real.sqrt 2) (f : Row n → ℂ) (z : Row n) :
    sphereGenerator (fun _ => b) f z = Berger.generator (Real.sqrt 2) f z := by
  subst b
  have h : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
    rw [← ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  simp [sphereGenerator,h]

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- A continuous adapted process on the unit sphere that solves the
martingale problem for all ambient C² tests. -/
structure Diffusion (c : Coord n) (P : Measure Ω) (ℱ : Filtration ℝ≥0 m)
    (V : ℝ → Ω → Row n) : Prop where
  observed : ∀ t : ℝ≥0, Measurable[ℱ t] (V t)
  paths : ∀ᵐ ω ∂P, ContinuousOn (fun t => V t ω) (Ici 0)
  sphere : ∀ t ω, Berger.OnSphere (V t ω)
  tests : ∀ f : Row n → ℂ, ContDiff ℝ 2 f →
    LocalTest P ℱ (fun t ω => f (V t ω)) (fun t ω => sphereGenerator c f (V t ω))

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n}

theorem row_diffusion {c : Coord n} (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem (speedDir c) P ℱ U) (r : Fin n) :
    Diffusion c P ℱ (rowPath U r) := by
  refine ⟨fun t => ?_,?_,fun t ω => weights_sum (U t ω) r,fun f hf => ?_⟩
  · have H := p.entry t r
    let _ := ℱ t
    exact Measurable.of_eval H
  · have hc : Continuous (fun X : Frame n => X r) :=
      (row_smooth r).continuous.comp continuous_subtypeVal
    exact p.paths.mono fun ω h => hc.comp_continuousOn h
  · have H := hp (fun M => f (M r)) (hf.comp (row_smooth r))
    simp_rw [speed_row c hf] at H
    exact H

end FlagAreas.Speeds
