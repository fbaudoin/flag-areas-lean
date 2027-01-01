module

public import FlagAreas.Bundle.Independence
public import FlagAreas.TwoPoint.Transfer

/-! Skew-product comparison with arbitrary initial matrix distribution. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Bundle

variable {n : ℕ} {r : Fin n}
variable {A B D : Mat n} {U : Frame n}

open Complex
open MeasureTheory Driver Area
open scoped NNReal Matrix.Norms.Operator

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Frame n} {Y : Noise n Ω}
    {t : ℝ} {M : Mesh t}

open FlagAreas.Normal FlagAreas.Symmetry FlagAreas.SkewProduct FlagAreas.PathArea
open ProbabilityTheory

variable {Γ : Type*} [b : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 b}
    {Z : ℝ → Γ → Frame n} {V : Frame n} {a : Selection n}
    {W : ℝ≥0 → Berger.Noise → ℝ}
open Mixture Construction
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {μ : Measure (Frame n)} [IsProbabilityMeasure μ]

theorem mixed_stage [NeZero n] (μ : Measure (Frame n)) [IsProbabilityMeasure μ]
    (p : ContinuousFrame P ℱ X) (hp : MatrixProblem direction P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω = 1)
    (q : ContinuousFrame Q 𝒢 Z) (hq : MatrixProblem horizontalDir Q 𝒢 Z)
    (hz : ∀ᵐ ω ∂Q, Z 0 ω = 1)
    (hw : IsBrownianReal W Berger.wiener) (hm : ∀ t, Measurable (W t)) :
    ((μ.prod Q).prod (copies n Berger.wiener)).map (stage Finset.univ (motion Z) W) =
      (μ.prod P).map (Uniqueness.tracePath (motion X)) := by
  let R := copies n Berger.wiener
  let f (z : Frame n × Γ × Inputs n) := stage Finset.univ (shifted z.1 Z) W z.2
  have H := measurePreserving_prodAssoc μ Q R
  have hf : Measurable f := (stage_meas (S := Finset.univ) (motion_cont μ q) hm).comp
    (measurable_fst.prodMk measurable_snd.fst |>.prodMk measurable_snd.snd)
  change Measure.map (f ∘ MeasurableEquiv.prodAssoc) ((μ.prod Q).prod R) = _
  rw [← Measure.map_map hf H.measurable,H.map_eq]
  ext E he
  rw [Measure.map_apply hf he,Measure.map_apply (Uniqueness.trace_meas (motion_cont μ p)) he,
    Measure.prod_apply (hf he),
    Measure.prod_apply (Uniqueness.trace_meas (motion_cont μ p) he)]
  apply lintegral_congr
  intro V
  have h₁ : ∀ᵐ ω ∂P, shifted V X 0 ω = V := hi.mono fun _ hx => by simp [Mixture.shifted,hx]
  have h₂ : ∀ᵐ ω ∂Q, shifted V Z 0 ω = V := hz.mono fun _ hx => by simp [Mixture.shifted,hx]
  have e := unitary_law (shifted_cont V q) (shifted_problem V hq)
    (shifted_cont V p) (shifted_problem V hp) h₂ h₁ hw hm
  have K := congrArg (fun ν : Measure (Uniqueness.Trace n) => ν E) e
  rw [Measure.map_apply (stage_meas (shifted_cont V q) hm) he,
    Measure.map_apply (Uniqueness.trace_meas (shifted_cont V p)) he] at K
  exact K

theorem stays {D : Directions n} (p : ContinuousFrame P ℱ X)
    (hp : MatrixProblem D P ℱ X) (hd : D = direction ∨ D = horizontalDir)
    (hi : ∀ᵐ ω ∂P, InChart (X 0 ω) r) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → InChart (X t ω) r := by
  have he : ∀ᵐ ω ∂P, projection X 0 ω ∈ Normal.interior r := by
    filter_upwards [hi] with x hx
    rw [projection,Normal.interior,mem_ofPred_eq,flag_weights]
    exact weight_pos _ _ hx
  filter_upwards [(Normal.project p hp hd).random_nonexit he] with x hx t ht j hj
  have hs := hx t ht j
  simp [projection,flag_weights,weights,hj] at hs

theorem product_law (hn : 2 ≤ n) (hp : MatrixProblem direction P ℱ X)
    (h : Solution P ℱ X Y 1 n) (hi : ∀ᵐ ω ∂P, InChart (X 0 ω) r)
    (hw : IsBrownianReal W Berger.wiener) (hm : ∀ t, Measurable (W t)) :
    P.map (fun x => (flagPath X x,signal Y x)) =
      (P.map (flagPath X)).prod ((copies n Berger.wiener).map (source W)) := by
  have : NeZero n := ⟨by omega⟩
  let μ := P.map (X 0)
  have h0 := Normal.observed h.continuous le_rfl
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff h0.aemeasurable).mpr inferInstance
  have hv : ∀ᵐ V ∂μ, InChart V r :=
    (ae_map_iff h0.aemeasurable (Mixture.chart_event r)).mpr hi
  obtain ⟨R,U,p,i,hu,cu⟩ := matrix_solution_continuous (1 : Frame n) direction_skew
  obtain ⟨S,V,q,j,hv',cv⟩ := matrix_solution_continuous (1 : Frame n) horizontalDir_skew
  have e : ∀ᵐ z ∂μ.prod (S : Measure _), InChart (motion V 0 z) r := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv,
      Measure.quasiMeasurePreserving_snd.ae j] with z hz he
    simpa [motion,he] using hz
  have H := stays (motion_cont μ q) (motion_problem μ q hv' cv) (.inr rfl) e
  apply of_stage hp h (stays h.continuous hp (.inl rfl) hi)
    (motion_cont μ q) H (horizontal_sums hn hv q j hv') hw hm
  refine (mixed_stage μ p hu i q hv' j hw hm).trans ?_
  apply Uniqueness.law direction_skew (motion_cont μ p) (motion_problem μ p hu cu) h.continuous hp
  have K := congrArg (Measure.map Symmetry.entries) (motion_initial (μ := μ) i)
  rw [Measure.map_map (entry_embedding n).measurable (Normal.observed (motion_cont μ p) le_rfl)] at K
  exact K.trans (Measure.map_map (entry_embedding n).measurable h0)

end FlagAreas.Bundle
