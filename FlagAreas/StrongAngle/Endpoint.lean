module

public import FlagAreas.StrongAngle.Condition
public import FlagAreas.StrongAngle.Restart
public import FlagAreas.TwoPoint.Past

/-! Endpoint Fourier formulas for strong solutions. -/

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

open Strong (future)
open StrongRadial (tail)
open TwoPoint (change)

open scoped FlagAreas.Normal
open TwoPoint (ends value value_meas value_bound on_sup)
open Endpoint (phase given)


theorem Solution.endpoint (hn : 2 ≤ n) (p : Solution P ℱ X B (off n) A)
    (hi : ∀ᵐ x ∂P, Dirichlet.inside (X 0 x)) : TwoPoint.Formula P X A := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨W,q,h,h₀⟩ := p.reference hi 0
  obtain ⟨D,U,C,Y,H,_,hd,hc,hs,_⟩ := Immersion.realize hn ⟨P,inferInstance⟩ q h
  change Immersion.System P ℱ 0 W D U C Y at H
  have e := p.flag H (Measure.map_congr h₀)
  have md (a : ℝ≥0) : Measurable (D a) := (hd a).mono (ℱ.le _) le_rfl
  have hm : Measurable (joint (flagWeights W 0) D) :=
    (Measurable.of_eval fun a => (Normal.pivot_cont 0).measurable.comp
      (q.observed a.coe_nonneg)).prodMk (Measurable.of_eval md)
  intro t ht u
  let a : ℝ≥0 := ⟨t,ht.le⟩
  let f := fun z : Pair n => phase u (z.2 a)
  let r := fun z : Pair n => (z.1 0,z.1 a)
  have hf : Measurable f := by unfold f phase; fun_prop
  have hr : Measurable r := by unfold r; fun_prop
  have hy : Integrable (f ∘ joint (flagWeights W 0) D) P :=
    (integrable_const (1:ℝ)).mono' (hf.comp hm).aestronglyMeasurable
      (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  exact condition_law hm p.meas e.symm hf hr (value_meas hn u ht) hy
    (TwoPoint.flag_formula hn q h hs.left (hc.mono fun _ hx => hx.continuousOn) md t ht u)

theorem Solution.past_zero (hn : 2 ≤ n) (p : Solution P ℱ X B (off n) A)
    (hi : ∀ᵐ x ∂P, Dirichlet.inside (X 0 x)) (ht : 0 < t) (u : Coord n) :
    P[fun x => phase u (A t x) | ℱ 0 ⊔ given (X t)] =ᵐ[P]
      fun x => value u t (X 0 x,X t x) := by
  let b (s : ℝ) := MeasurableSpace.comap (ends X s) inferInstance
  have hy : Measurable (ends X t) := (p.radial.meas le_rfl).prodMk (p.radial.meas ht.le)
  have h0 := p.radial.initial_meas
  have eq : ℱ 0 ⊔ given (X t) = ℱ 0 ⊔ b t := by
    apply le_antisymm
    · have h' : Measurable[b t] (X t) :=
        measurable_snd.comp (show Measurable[b t] (ends X t) from Measurable.of_comap_le le_rfl)
      exact sup_le_sup_left h'.comap_le _
    have h' : Measurable[ℱ 0 ⊔ given (X t)] (X t) := Measurable.of_comap_le le_sup_right
    exact sup_le le_sup_left ((h0.mono (show ℱ 0 ≤ ℱ 0 ⊔ given (X t) from le_sup_left)
      le_rfl).prodMk h').comap_le
  change P[fun x => phase u (A t x) | ℱ 0 ⊔ given (X t)] =ᵐ[P] value u t ∘ ends X t
  rw [eq]
  apply on_sup (ℱ.le 0) hy.comap_le
  · exact (integrable_const (1:ℝ)).mono'
      ((show Measurable (phase u) by unfold phase; fun_prop).comp
        ((p.angular.seen ⟨t,ht.le⟩).mono (ℱ.le _) le_rfl)).aestronglyMeasurable
          (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  · exact (integrable_const (1:ℝ)).mono'
      ((value_meas hn u ht).comp hy).aestronglyMeasurable
      (.of_forall fun _ => value_bound hn u ht _)
  · intro E he he'
    have : IsProbabilityMeasure (cond P E) := cond_isProbabilityMeasure he'
    exact Solution.endpoint hn (p.condition he) (cond_absolutelyContinuous.ae_le hi) t ht u
  exact ((value_meas hn u ht).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable

theorem Solution.past (hn : 2 ≤ n) (p : Solution P ℱ X B (off n) A)
    (hi : ∀ᵐ x ∂P, Dirichlet.inside (X 0 x)) (a : ℝ≥0) (ht : 0 < t) (u : Coord n) :
    P[fun x => phase u (A (a+t) x - A a x) | ℱ a ⊔ given (X (a+t))] =ᵐ[P]
      fun x => value u t (X a x,X (a+t) x) := by
  have : NeZero n := ⟨by omega⟩
  have h₀ : ∀ᵐ x ∂P, Dirichlet.inside (tail a X 0 x) := by
    simp only [tail,add_zero]
    exact (p.radial.inside hi).mono fun _ hx => hx a a.coe_nonneg
  have H := Solution.past_zero hn (p.restart a) h₀ ht u
  have he : Normal.later ℱ a 0 = ℱ a := by change ℱ (a+0) = _;rw [add_zero]
  simpa only [he,tail,TwoPoint.change,add_zero] using H

end FlagAreas.StrongAngle
