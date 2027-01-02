module

public import FlagAreas.StrongRadial.Transfer
public import FlagAreas.Spherical.Section
public import FlagAreas.Strong.Converse

/-! Strong solutions of the simplex equation on the given filtered space. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongRadial

open ProbabilityTheory
open SkewProduct (together)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t : ℝ} [IsProbabilityMeasure P] {c : Rates n}

open Berger
open scoped FlagAreas.Normal
variable {W : Ω → Coord n}


def startFrame (r : Fin n) (x : Coord n) :=
  flipFrame (Spherical.sectionFrame r (fun i => (Real.sqrt (x i) : ℂ)))

theorem start_meas (r : Fin n) : Measurable (startFrame r) := by
  have H : Measurable (fun x : Coord n => Spherical.sectionFrame r
      (fun i => (Real.sqrt (x i) : ℂ))) :=
    (Spherical.section_meas r).comp (Measurable.of_eval fun i => by fun_prop)
  apply (Normal.entry_embedding n).measurable_comp_iff.mp
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp
    ((Normal.entry_embedding n).measurable.comp H))

theorem start_spec (r : Fin n) {x : Coord n} (hx : Dirichlet.inside x) :
    weights (startFrame r x) r = x := by
  let z : Row n := fun i => ↑(Real.sqrt (x i))
  have he : masses z = x := by
    funext j
    rw [masses]
    simp only [z,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hx.1 j).le]
  have hz : OnSphere z := by
    change ∑ j, masses z j = 1
    rw [he,hx.2]
  exact (congrArg masses (Spherical.section_spec r hz)).trans he

theorem reference_polar [NeZero n] (r : Fin n) (hw : Measurable[ℱ 0] W)
    (hi : ∀ᵐ x ∂P, Dirichlet.inside (W x)) (b : Brownian P ℱ B (off n)) :
    ∃ U Y, Normal.Diffusion P ℱ (Geometry.projection U) ∧
      ContinuousFrame P ℱ U ∧ MatrixProblem horizontalDir P ℱ U ∧
      Polar.Equations P ℱ r U Y (off n) ∧
      massPath (rowPath U r) 0 =ᵐ[P] W := by
  obtain ⟨U,p,h₀,_⟩ := Strong.horizontal ((start_meas r).comp hw) b
  have hp := (Strong.converse horizontalDir_skew (horizontal_diagonal n)
    (horizontal_correction n) p.continuous b p.equation).1
  have q := Normal.project p.continuous hp (.inr rfl)
  have he : massPath (rowPath U r) 0 =ᵐ[P] W := by
    filter_upwards [h₀,hi] with x hx h
    change weights (U 0 x) r = _
    rw [hx,Function.comp_apply,start_spec r h]
  have hI : ∀ᵐ x ∂P, Geometry.projection U 0 x ∈ Normal.interior r := by
    filter_upwards [he,hi] with x hx h
    change weights (U 0 x) r = W x at hx
    intro i
    rw [Geometry.projection,flag_weights,hx]
    exact h.1 i
  have hin : Inside P U r := by
    filter_upwards [q.random_nonexit hI] with x hx t ht i
    have H := hx t ht i
    rw [Geometry.projection,flag_weights,weights] at H
    intro e
    simp [e] at H
  obtain ⟨_,Y,hy⟩ := Polar.equations r p (Polar.symmetric_off n) hp hin
    (standard_horizontal n) (fun V => horizontal_data V r)
  exact ⟨U,Y,q,p.continuous,hp,hy,he⟩

theorem reference [NeZero n] (r : Fin n) (hw : Measurable[ℱ 0] W)
    (hi : ∀ᵐ x ∂P, Dirichlet.inside (W x)) (b : Brownian P ℱ B (off n)) :
    ∃ U Y, Normal.Diffusion P ℱ (Geometry.projection U) ∧
      Solution P ℱ (massPath (rowPath U r)) Y (off n) ∧
      massPath (rowPath U r) 0 =ᵐ[P] W := by
  obtain ⟨U,Y,q,p,_,hy,he⟩ := reference_polar r hw hi b
  exact ⟨U,Y,q,of_polar p hy,he⟩

theorem horizontal [NeZero n] (hw : Measurable[ℱ 0] W)
    (hi : ∀ᵐ x ∂P, Dirichlet.inside (W x)) (b : Brownian P ℱ B (off n)) :
    ∃ X, Solution P ℱ X B (off n) ∧ X 0 =ᵐ[P] W ∧
      ∀ Z, Solution P ℱ Z B (off n) → Z 0 =ᵐ[P] W →
        ∀ᵐ x ∂P, ∀ t, 0 ≤ t → X t x = Z t x := by
  obtain ⟨U,Y,_,p,h⟩ := reference 0 hw hi b
  obtain ⟨X,q,hq,_⟩ := on_space p hw b (Measure.map_congr h.symm)
  exact ⟨X,q,hq,fun Z z hz => pathwise q z (hq.trans hz.symm)
    (fun _ _ _ _ _ => EventuallyEq.rfl)⟩

end FlagAreas.StrongRadial
