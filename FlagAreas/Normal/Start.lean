module

public import FlagAreas.Normal.Law
public import FlagAreas.SkewProduct.Fair

/-! A flag diffusion with any prescribed initial law, via independent unitary motion. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 k}
    {V' : ℝ → Γ → Frame n} {s t u : ℝ} {A : Set Ω} {g : FullFlag n → ℂ}
    [IsProbabilityMeasure Q]

open SkewProduct Construction

variable {μ : Measure (FullFlag n)}

def randomStart (V' : ℝ → Γ → Frame n) (t : ℝ) (z : FullFlag n × Γ) :=
  act (V' t z.2) z.1

def enlarged (n : ℕ) (𝒢 : Filtration ℝ≥0 k) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (FullFlag n × Γ)) :=
  together ⊤ 𝒢

omit [IsProbabilityMeasure Q] in
theorem start_seen (q : ContinuousFrame Q 𝒢 V') (t : ℝ≥0) :
    Measurable[enlarged n 𝒢 t] (randomStart V' t) := by
  have he := q.entry t
  let _ := 𝒢 t
  have H : Measurable (V' t) := (entry_embedding n).measurable_comp_iff.mp
    (Measurable.of_eval fun i => Measurable.of_eval fun j => he i j)
  have K := (joint n).measurable.comp
    ((H.comp (measurable_snd (α := FullFlag n))).prodMk measurable_fst)
  exact K

omit k in
theorem start_paths (hc : ∀ y, ContinuousOn (fun t => V' t y) (Ici 0)) (z : FullFlag n × Γ) :
    ContinuousOn (fun t => randomStart V' t z) (Ici 0) := by
  have H := (joint n).comp_continuousOn ((hc z.2).prodMk (continuousOn_const (c := z.1)))
  exact H

variable [IsProbabilityMeasure μ]

theorem start_int (q : ContinuousFrame Q 𝒢 V') (hg : Continuous g) (ht : 0 ≤ t) :
    Integrable (fun z => g (randomStart V' t z)) (μ.prod Q) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have H := (start_seen q ⟨t,ht⟩).mono ((enlarged n 𝒢).le _) le_rfl
  exact (integrable_const C).mono' (hg.measurable.comp H).aestronglyMeasurable
    (.of_forall fun _ => hC _ trivial)

theorem start_problem (q : ContinuousFrame Q 𝒢 V') (hq : MatrixProblem direction Q 𝒢 V')
    (hc : ∀ y, ContinuousOn (fun t => V' t y) (Ici 0)) :
    Diffusion (μ.prod Q) (enlarged n 𝒢) (randomStart V') := by
  refine ⟨start_seen q,.of_forall (start_paths hc),?_⟩
  intro f h
  apply Fair.localTest
  have reg : SkewProduct.Regular (μ.prod Q) (enlarged n 𝒢) (randomStart V') :=
    ⟨fun f hf t => hf.measurable.comp (start_seen q t),.of_forall (start_paths hc)⟩
  refine SkewProduct.fair reg (start_paths hc) (smooth_cont h) (gen_cont h) ?_
  intro s A ha t ht
  apply other_deriv (f := fun a z => f (randomStart V' a z))
    (g := fun a z => generator h (randomStart V' a z)) ((enlarged n 𝒢).le _ _ ha) ht
    (fun a ha => start_int q (smooth_cont h) (s.val_nonneg.trans ha.le))
    (fun a ha => start_int q (gen_cont h) (s.val_nonneg.trans ha.le))
  · obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn (gen_cont h).continuousOn
    exact ⟨D,fun _ _ _ => hD _ trivial⟩
  intro x a hsa
  let W := rep x
  have he : MeasurableSet[𝒢 (s:ℝ).toNNReal] {y | (x,y) ∈ A} := by
    rw [Real.toNNReal_coe]
    let _ := 𝒢 s
    exact measurable_prodMk_left ha
  have F := Uniqueness.translate_smooth h.regular W
  have H := Uniqueness.event_deriv (hq _ F) (q.bounded _ F) s.val_nonneg he hsa
  have E (V : Frame n) : Uniqueness.translate h.extensor W V = f (act V x) :=
    h.eval (V*W)
  have D (V : Frame n) : matrixOperator direction (Uniqueness.translate h.extensor W) V =
      generator h (act V x) := by
    rw [Symmetry.full_translate h.regular]
    change _ = h.laplacian (flag (V*W)) / 2
    rw [h.lap_of_extension h.eval]
    ring
  simp_rw [E,D] at H
  exact H

omit [IsProbabilityMeasure μ] in
theorem start_initial (h0 : ∀ᵐ y ∂Q, V' 0 y = 1) :
    (μ.prod Q).map (randomStart V' 0) = μ := by
  have E : randomStart V' 0 =ᵐ[μ.prod Q] Prod.fst := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h0] with z hz
    simp only [randomStart,hz,act,one_mul,flag_rep]
  rw [Measure.map_congr E,Measure.map_fst_prod,measure_univ,one_smul]

theorem exists_start [NeZero n] (μ : Measure (FullFlag n)) [IsProbabilityMeasure μ] :
    ∃ (R : ProbabilityMeasure (FullFlag n × Sample n))
      (ℋ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (FullFlag n × Sample n)))
      (X : ℝ → FullFlag n × Sample n → FullFlag n),
      Diffusion (R : Measure _) ℋ X ∧ (R : Measure _).map (X 0) = μ := by
  obtain ⟨Q,V,q,hi,hp,hc⟩ := matrix_solution_continuous (1 : Frame n) direction_skew
  exact ⟨⟨μ.prod (Q : Measure _),inferInstance⟩,_,_,start_problem q hp hc,start_initial hi⟩

end FlagAreas.Normal
