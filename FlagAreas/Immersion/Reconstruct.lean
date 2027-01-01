module

public import FlagAreas.Immersion.Identify

/-! Reconstruction on the original filtered space from any global solution in the chart. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Immersion

open FlagAreas.Normal FlagAreas.Construction
open scoped ENNReal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 k}
    {Y : ℝ → Γ → FullFlag n} {V' : ℝ → Γ → Frame n}
    {s t : ℝ} {A : Set Ω} {B : Set Γ} {w : Ω → ℝ≥0∞}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open PathArea Symmetry

variable {a : Selection n}

open Area Mixture

structure Reconstruction (P : Measure Ω) (ℱ : Filtration ℝ≥0 m)
    (X : ℝ → Ω → FullFlag n) (r : Fin n) (a : Selection n) : Prop where
  cont : ContinuousFrame P ℱ (recovered a r X)
  problem : MatrixProblem horizontalDir P ℱ (recovered a r X)
  realizes : Realizes (P.map (Affine.flags X)) r a
  initial : ∀ᵐ x ∂P, Positive r (recovered a r X 0 x)
  projection : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → InChart (recovered a r X t x) r ∧
    Geometry.projection (recovered a r X) t x = X t x ∧
    (↑(recovered a r X t x) : Mat n) =
      SkewProduct.liftMatrix ((X t x).chart r) (area a r t (Affine.flags X x))

theorem reconstruct (hn : 2 ≤ n) (p : Diffusion P ℱ X)
    (h : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r) :
    ∃ a : Selection n, Reconstruction P ℱ X r a := by
  have : NeZero n := ⟨by omega⟩
  let L := frame r ∘ X 0
  have hm : Measurable L := (frame_meas r).comp (p.observed le_rfl)
  let μ := P.map L
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hv : ∀ᵐ V ∂μ, Positive r V :=
    (ae_map_iff hm.aemeasurable (positive_meas r)).mpr (h.mono fun _ hx => frame_positive hx)
  obtain ⟨Q,U,q,hi,hq,hc⟩ := matrix_solution_continuous (1 : Frame n) horizontalDir_skew
  let R := μ.prod (Q : Measure (Sample n))
  have c := motion_cont μ q
  have b := motion_problem μ q hq hc
  have d := Normal.project c b (.inr rfl)
  have he : P.map (X 0) = R.map (projection (motion U) 0) := by
    have H : R.map (motion U 0) = μ := motion_initial hi
    change _ = R.map (flag ∘ motion U 0)
    rw [← Measure.map_map (flag_measurable n) (Normal.observed c le_rfl),H]
    unfold μ
    rw [Measure.map_map (flag_measurable n) hm]
    exact Measure.map_congr (h.mono fun _ hx => (frame_spec hx).2.1.symm)
  have hu : ∀ᵐ z ∂R, Positive r (motion U 0 z) := by
    apply ae_of_ae_map (Normal.observed c le_rfl).aemeasurable
    rw [motion_initial hi]
    exact hv
  have H : ∀ᵐ z ∂R, ∀ t, 0 ≤ t → InChart (motion U t z) r := by
    have init : ∀ᵐ z ∂R, projection (motion U) 0 z ∈ Normal.interior r := by
      filter_upwards [hu] with z hz
      simp only [projection,Normal.interior,mem_ofPred_eq,flag_weights]
      exact weight_pos _ _ hz.1
    filter_upwards [d.random_nonexit init] with z hz t ht j hj
    have hs := hz t ht j
    simp [projection,flag_weights,weights,hj] at hs
  have hs := horizontal_sums hn (hv.mono fun _ hx => hx.1) q hi hq
  obtain ⟨a,ha,hae⟩ := realize c hs ((c.lift H).paths.mono fun _ hx => hx.2)
  have hr := recover_reference c hu H ha hs
  obtain ⟨C,B⟩ := recovered_problem p (p.random_affine h) c b he ha hr
  have hl := p.law d he
  refine ⟨a,C,B,?_,?_,recovered_spec (p.random_affine h) a⟩
  · rw [hl]
    exact ha
  have hm0 : Measurable (lift a r 0) := (lift_past a r).1 0
  have E : P.map (recovered a r X 0) = R.map (motion U 0) := by
    rw [recovered,← Measure.map_map hm0 p.meas,hl,Measure.map_map hm0 d.meas]
    exact Measure.map_congr (hr.mono fun _ hx => hx 0 le_rfl)
  apply ae_of_ae_map (Normal.observed C le_rfl).aemeasurable
  rw [E]
  exact (ae_map_iff (Normal.observed c le_rfl).aemeasurable (positive_meas r)).mpr hu

end FlagAreas.Immersion
