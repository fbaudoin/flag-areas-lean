module

public import FlagAreas.Immersion.Joint
public import FlagAreas.Polar.Angular
public import FlagAreas.Stratonovich.Matrix

/-! Simultaneous realizations for a prescribed global flag diffusion. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Patching FlagAreas.Gaussian
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Immersion

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {Y Z : ℝ → Ω → Coord n} {T : ℝ≥0}
    {A : ℝ → Ω → State n} {B : Cov n}

open FlagAreas.Normal FlagAreas.Construction FlagAreas.PathArea

variable {X : ℝ → Ω → FullFlag n} {r : Fin n} {a : Selection n}
    [IsProbabilityMeasure P]

open Area

structure System (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 m) (r : Fin n)
    (X : ℝ → Ω → FullFlag n) (A : ℝ → Ω → State n)
    (U : ℝ → Ω → Frame n) (B Y : Driver.Noise n Ω) : Prop where
  matrix : Driver.Solution P ℱ U B (Driver.off n) (n-1 : ℝ)
  symmetric : Stratonovich.Equation P U B
  affine : Driver.AffineEquation P r U B
  polar : Polar.Equations P ℱ r U Y (Driver.off n)
  horizontal : MatrixProblem horizontalDir P ℱ U
  lift : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → InChart (U t x) r ∧ Geometry.projection U t x = X t x ∧
    A t x = wind (rowPath U r) t x ∧
    SkewProduct.liftMatrix ((X t x).chart r) (A t x) = U t x
  joint : Joint.Problem P ℱ r X A
  fourier : Formula 0 P (flagWeights X r) A
  gaussian : Conditional 0 P (flagWeights X r) A
  increments : ConditionalIncrements 0 P (flagWeights X r) A

theorem system (hn : 2 ≤ n) (p : Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ x ∂P, ContinuousOn (fun t => A t x) (Ici 0))
    (ha : ∀ t : ℝ≥0, Measurable[ℱ t] (A t)) :
    ∃ U B Y, System P ℱ r X A U B Y := by
  obtain ⟨a,h⟩ := reconstruct hn p hi
  have q := p.random_affine hi
  obtain ⟨B,hB⟩ := Driver.horizontal h.cont h.problem
  have hI : Driver.Inside P (recovered a r X) r := h.projection.mono fun _ hx t ht => (hx t ht).1
  obtain ⟨af,Y,hY⟩ := Polar.equations r hB (Polar.symmetric_off n) h.problem hI
    (Driver.standard_horizontal n) (fun V => horizontal_data V r)
  obtain ⟨F,G,D⟩ := gaussian_area hn p hi s c (fun t => (ha t).mono (ℱ.le t) le_rfl)
  refine ⟨_,B,Y,hB,Stratonovich.horizontal hB h.problem,af,hY,h.problem,?_,
    h.joint p q s c ha,F,G,D⟩
  filter_upwards [h.projection,h.identify p q s c,h.wind_eq p] with x hx he hw t ht
  exact ⟨(hx t ht).1,(hx t ht).2.1,he t ht,by rw [he t ht,hw t ht,(hx t ht).2.2]⟩

def Realization (P : ProbabilityMeasure Ω) (ℱ : Filtration ℝ≥0 m)
    (r : Fin n) (X : ℝ → Ω → FullFlag n) : Prop :=
  ∃ (A : ℝ → Ω → State n), ∃ U B Y, System P ℱ r X A U B Y ∧
    (∀ t, Measurable (A t)) ∧ (∀ t : ℝ≥0, Measurable[ℱ t] (A t)) ∧
    (∀ᵐ x ∂(P : Measure Ω), Continuous (fun t => A t x)) ∧
    AllSums P r (flagCoordinates X r) A ∧
    Tendsto (fun t => P.map (fun x => t⁻¹ • A t x)) atTop (𝓝 (limitLaw n))

theorem realize (hn : 2 ≤ n) (P : ProbabilityMeasure Ω) (p : Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂(P : Measure Ω), X 0 x ∈ Normal.interior r) :
    Realization P ℱ r X := by
  obtain ⟨a,hm,ha,hc,hs,hl⟩ := Mixture.area_limit hn P (p.random_affine hi)
  obtain ⟨U,B,Y,h⟩ := system hn p hi hs.left (hc.mono fun _ hx => hx.continuousOn) ha
  exact ⟨_,U,B,Y,h,hm,ha,hc,hs,hl⟩

/-- All charts are available after every fixed positive delay, even
if the starting flag lies outside every chart used here. -/
theorem realize_after (hn : 2 ≤ n) (P : ProbabilityMeasure Ω) (p : Diffusion P ℱ X)
    (r : Fin n) (s : ℝ≥0) (hs : 0 < s) :
    Realization P (Normal.later ℱ s) r (Normal.after s X) := by
  apply realize hn P (p.restart s)
  filter_upwards [p.entrance] with x hx
  simpa only [Normal.after,add_zero] using hx s hs r

end FlagAreas.Immersion
