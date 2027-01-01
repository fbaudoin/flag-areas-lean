module

public import FlagAreas.TwoPoint.Event

/-! Conditional characteristic function given the entire past and the final weight. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Dirichlet
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.TwoPoint

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {u x y : Coord n} {t : ℝ}
open scoped FlagAreas.Normal
open Mixture Area Construction

variable {μ : Measure (Frame n)} {E : Set (Pair n)} [IsProbabilityMeasure P]
open ProbabilityTheory
open scoped ENNReal

variable {B : Set Ω}

theorem past_zero (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r)
    (h : AllSums P r (flagCoordinates X r) A)
    (c : ∀ᵐ ω ∂P, ContinuousOn (fun t => A t ω) (Ici 0))
    (ha : ∀ t : ℝ≥0, Measurable (A t)) (ht : 0 < t) (u : Coord n) :
    let Y := flagWeights X r
    P[fun ω => phase u (A t ω) | ℱ 0 ⊔ given (Y t)] =ᵐ[P]
      fun ω => value u t (Y 0 ω,Y t ω) := by
  let Y := flagWeights X r
  let b (s : ℝ) := MeasurableSpace.comap (ends Y s) inferInstance
  have H (s : ℝ) (hs : 0 ≤ s) : Measurable (Y s) :=
    (Normal.pivot_cont r).measurable.comp (p.observed hs)
  have hy : Measurable (ends Y t) := (H 0 le_rfl).prodMk (H t ht.le)
  have h0 : Measurable[ℱ 0] (Y 0) := (Normal.pivot_cont r).measurable.comp (p.adapted 0)
  have eq : ℱ 0 ⊔ given (Y t) = ℱ 0 ⊔ b t := by
    apply le_antisymm
    · have h' : Measurable[b t] (Y t) :=
        measurable_snd.comp (show Measurable[b t] (ends Y t) from Measurable.of_comap_le le_rfl)
      exact sup_le_sup_left h'.comap_le _
    have h' : Measurable[ℱ 0 ⊔ given (Y t)] (Y t) := Measurable.of_comap_le le_sup_right
    exact sup_le le_sup_left ((h0.mono (show ℱ 0 ≤ ℱ 0 ⊔ given (Y t) from le_sup_left)
      le_rfl).prodMk h').comap_le
  change P[fun ω => phase u (A t ω) | ℱ 0 ⊔ given (Y t)] =ᵐ[P] value u t ∘ ends Y t
  rw [eq]
  apply on_sup (ℱ.le 0) hy.comap_le
  · exact (integrable_const (1:ℝ)).mono'
      ((show Measurable (phase u) by unfold phase; fun_prop).comp
        (ha ⟨t,ht.le⟩)).aestronglyMeasurable (.of_forall fun _ =>
          (Complex.norm_exp_ofReal_mul_I _).le)
  · exact (integrable_const (1:ℝ)).mono'
      ((value_meas hn u ht).comp hy).aestronglyMeasurable
      (.of_forall fun _ => value_bound hn u ht _)
  · intro E he he'
    have : IsProbabilityMeasure (cond P E) := cond_isProbabilityMeasure he'
    exact flag_formula hn (event p he he') (cond_absolutelyContinuous.ae_le hi)
      (sums_event h he').left (cond_absolutelyContinuous.ae_le c) ha t ht u
  exact ((value_meas hn u ht).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable

/-- Given the full filtration at time s and the terminal radial vector,
the conditional Fourier transform depends only on the two radial endpoints. -/
theorem past (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r)
    (h : AllSums P r (flagCoordinates X r) A)
    (c : ∀ᵐ ω ∂P, ContinuousOn (fun t => A t ω) (Ici 0))
    (ha : ∀ t : ℝ≥0, Measurable (A t)) (s : ℝ≥0) (ht : 0 < t) (u : Coord n) :
    let Y := flagWeights X r
    P[fun ω => phase u (A (s+t) ω - A s ω) | ℱ s ⊔ given (Y (s+t))] =ᵐ[P]
      fun ω => value u t (Y s ω,Y (s+t) ω) := by
  obtain ⟨e,S,C⟩ := restart_data p hi h c s
  have M (t : ℝ≥0) : Measurable (change s A t) := (ha (s+t)).sub (ha s)
  have H := past_zero hn (p.restart s) e S C M ht u
  have he : Normal.later ℱ s 0 = ℱ s := by change ℱ (s+0) = _;rw [add_zero]
  have hy (v : ℝ) : flagWeights (Normal.after s X) r v = flagWeights X r (s+v) := rfl
  simpa only [he,hy,change,add_zero] using H

end FlagAreas.TwoPoint
