module

public import FlagAreas.BergerMetric.Unique
public import FlagAreas.BergerMetric.Projection
public import FlagAreas.Metric.Converse

/-! The intrinsic Brownian martingale problem on the Berger sphere. -/

open Filter Topology Set FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff Manifold RealInnerProductSpace

@[expose] public noncomputable section

namespace FlagAreas.BergerMetric

open Surface (E Sphere row)
open FlagAreas.Metric (dot)
variable {n : ℕ} [NeZero n] {b : ℝ}


local notation "I" => 𝓘(ℝ, Model n)
local notation "J" => 𝓘(ℝ, E n)

open Bundle ContinuousLinearMap

variable {f : Sphere n → ℝ} {F : Row n → ℝ}

attribute [local instance] tanNormable
open MeasureTheory
variable {g : Sphere n → ℝ} {G L : Row n → ℝ}

open scoped NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Sphere n}


def ambientPath (X : ℝ → Ω → Sphere n) (t : ℝ) (y : Ω) := position (X t y)

structure Problem (hb : b ≠ 0) (P : Measure Ω) (ℱ : Filtration ℝ≥0 m)
    (X : ℝ → Ω → Sphere n) : Prop where
  observed : ∀ s : ℝ, 0 ≤ s → Measurable[ℱ s.toNNReal] (X s)
  paths : ∀ᵐ y ∂P, ContinuousOn (fun s => X s y) (Ici 0)
  tests : ∀ (f l : Sphere n → ℝ) (h : ContMDiff I 𝓘(ℝ, ℝ) 2 f), Weak hb h l →
    LocalTest P ℱ (fun t y => f (X t y)) (fun t y => l (X t y) / 2)

omit [NeZero n] in
theorem position_injective (n : ℕ) : Function.Injective (position (n := n)) :=
  fun _ _ h => Subtype.ext ((coords n).injective h)

omit [NeZero n] in
theorem embedding (n : ℕ) : MeasurableEmbedding (position (n := n)) :=
  (position_cont n).measurableEmbedding (position_injective n)

theorem iff (hb : b ≠ 0) :
    Problem hb P ℱ X ↔ Metric.Problem b P ℱ (ambientPath X) := by
  constructor
  · intro p
    refine ⟨fun s hs => (position_cont n).measurable.comp (p.observed s hs),
      p.paths.mono fun y hy => ⟨(position_cont n).comp_continuousOn hy,
        fun s _ => sphere (X s y)⟩,?_⟩
    intro F L hF hL
    exact p.tests _ _ (restrict hF) ((weak_iff hb (restrict hF) hF (fun _ => rfl) hL.1).mpr hL)
  · intro p
    refine ⟨fun s hs => (embedding n).measurable_comp_iff.mp (p.observed s hs),?_,?_⟩
    · have he := ((position_cont n).isClosedEmbedding (position_injective n)).isInducing
      exact p.paths.mono fun y hy => he.continuousOn_iff.mpr hy.1
    intro f l h hl
    obtain ⟨F,hF,eF⟩ := extension h
    obtain ⟨L,hL,rfl⟩ := continuous_extension hl.1
    have H := p.tests F L hF ((weak_iff hb h hF eF hL).mp hl)
    simp only [ambientPath,position,eF] at H
    exact H


def path (X : ℝ → Ω → Sphere n) (y : Ω) (t : ℝ≥0) := X t y

theorem Problem.meas {hb : b ≠ 0} (p : Problem hb P ℱ X) (t : ℝ≥0) : Measurable (X t) :=
  (p.observed t t.val_nonneg).mono (ℱ.le _) le_rfl

theorem Problem.law {hb : b ≠ 0} [IsProbabilityMeasure P] {Γ : Type*} [m' : MeasurableSpace Γ]
    {Q : Measure Γ} [IsProbabilityMeasure Q] {𝒢 : Filtration ℝ≥0 m'} {Y : ℝ → Γ → Sphere n}
    (p : Problem hb P ℱ X) (q : Problem hb Q 𝒢 Y) (init : P.map (X 0) = Q.map (Y 0)) :
    P.map (path X) = Q.map (path Y) := by
  have he : P.map (ambientPath X 0) = Q.map (ambientPath Y 0) := by
    change P.map (position ∘ X 0) = Q.map (position ∘ Y 0)
    rw [← Measure.map_map (embedding n).measurable (show Measurable (X 0) from p.meas 0),
      ← Measure.map_map (embedding n).measurable (show Measurable (Y 0) from q.meas 0),init]
  have H := Metric.Problem.law (NeZero.pos n) hb ((iff hb).mp p) ((iff hb).mp q) he
  let R := Function.extend position id (fun _ => project (0 : Fin n) 1)
  have hR : Measurable R := (embedding n).measurable_extend measurable_id measurable_const
  let G (z : ℝ≥0 → Row n) := fun t => R (z t)
  have hG : Measurable G := Measurable.of_eval fun t => hR.comp (measurable_pi_apply t)
  have L := congrArg (Measure.map G) H
  have he (x : Sphere n) : R (position x) = x :=
    (position_injective n).extend_apply id (fun _ => project (0 : Fin n) 1) x
  have E : G ∘ Berger.tracePath (ambientPath X) = path X :=
    funext fun y => funext fun t => he _
  have F : G ∘ Berger.tracePath (ambientPath Y) = path Y :=
    funext fun y => funext fun t => he _
  have hX : Measurable (Berger.tracePath (ambientPath X)) :=
    Measurable.of_eval fun t => (embedding n).measurable.comp (p.meas t)
  have hY : Measurable (Berger.tracePath (ambientPath Y)) :=
    Measurable.of_eval fun t => (embedding n).measurable.comp (q.meas t)
  rw [Measure.map_map hG hX,Measure.map_map hG hY,E,F] at L
  exact L

end FlagAreas.BergerMetric
