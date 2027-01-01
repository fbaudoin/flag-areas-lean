module

public import FlagAreas.SkewProduct.Average

/-! A column rotation on two independent filtered spaces. -/

open FlagAreas.Berger FlagAreas.Construction
open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.SkewProduct

variable {n : ℕ}


variable {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 m} {𝒢 : Filtration ℝ≥0 k} {A : Set (Ω × Γ)}
    {s t : ℝ} {U : ℝ → Ω → Frame n} {V : ℝ → Γ → Frame 1}
    {S : Finset (Fin n)} {i : Fin n} {F : Mat n → ℂ}

def together (ℱ : Filtration ℝ≥0 m) (𝒢 : Filtration ℝ≥0 k) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω × Γ)) where
  seq t := (ℱ t).prod (𝒢 t)
  mono' := fun _ _ h => MeasurableSpace.prod_mono (ℱ.mono h) (𝒢.mono h)
  le' t := MeasurableSpace.prod_mono (ℱ.le t) (𝒢.le t)

def paired (i : Fin n) (U : ℝ → Ω → Frame n) (V : ℝ → Γ → Frame 1)
    (r u : ℝ) (z : Ω × Γ) := turn i (U r z.1) (V u z.2)

def turned (i : Fin n) (U : ℝ → Ω → Frame n) (V : ℝ → Γ → Frame 1)
    (r : ℝ) := paired i U V r r

theorem turn_meas {X : Ω → Frame n} {Y : Γ → Frame 1}
    (hX : ∀ a b, Measurable (fun x => X x a b))
    (hY : ∀ a b, Measurable (fun y => Y y a b)) (a b : Fin n) :
    Measurable (fun z : Ω × Γ => turn i (X z.1) (Y z.2) a b) := by
  simp only [turn_entry]
  by_cases h : i = b
  · simp only [h]
    exact ((hX _ _).comp measurable_fst).mul ((hY _ _).comp measurable_snd)
  · simp only [h,ite_false,mul_one]
    exact (hX _ _).comp measurable_fst

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem pair_paths (p : ContinuousFrame P ℱ U) (q : ContinuousFrame Q 𝒢 V) [SFinite Q] :
    ∀ᵐ z ∂P.prod Q, ContinuousOn (fun a : ℝ × ℝ => paired i U V a.1 a.2 z)
      (Ici 0 ×ˢ Ici 0) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae p.paths,
    Measure.quasiMeasurePreserving_snd.ae q.paths] with z hx hy
  exact (turn_cont i).comp_continuousOn
    ((hx.comp continuous_fst.continuousOn (fun (x : ℝ × ℝ) (h : x ∈ Ici (0:ℝ) ×ˢ Ici (0:ℝ)) => h.1)).prodMk
      (hy.comp continuous_snd.continuousOn (fun (x : ℝ × ℝ) (h : x ∈ Ici (0:ℝ) ×ˢ Ici (0:ℝ)) => h.2)))

omit [IsProbabilityMeasure P] in
theorem turned_cont (p : ContinuousFrame P ℱ U) (q : ContinuousFrame Q 𝒢 V) :
    ContinuousFrame (P.prod Q) (together ℱ 𝒢) (turned i U V) := by
  constructor
  · intro t a b
    exact @turn_meas n Ω Γ (ℱ t) (𝒢 t) i (U t) (V t) (p.entry t) (q.entry t) a b
  · exact fun t ht => turn_meas (p.negative t ht) (q.negative t ht)
  · filter_upwards [pair_paths (i := i) p q] with z hz
    exact hz.comp (continuous_id.prodMk continuous_id).continuousOn (fun _ h => ⟨h,h⟩)

theorem frame_eval {X : Ω → Frame n} (hx : ∀ a b, Measurable (fun x => X x a b))
    {G : Frame n → ℂ} (hg : Continuous G) : Measurable (fun x => G (X x)) := by
  let _ : MeasurableSpace (Mat n) := borel _
  have : BorelSpace (Mat n) := ⟨rfl⟩
  have H : Continuous (Matrix.of : (Fin n → Fin n → ℂ) → Mat n) :=
    continuous_matrix fun a b => (continuous_apply b).comp (continuous_apply a)
  have he : Measurable (fun x => (X x : Mat n)) :=
    H.measurable.comp (Measurable.of_eval fun a => Measurable.of_eval fun b => hx a b)
  exact hg.measurable.comp (Measurable.subtype_mk he)

variable {G : Frame n → ℂ} {r u : ℝ}

theorem pair_int (p : ContinuousFrame P ℱ U) (q : ContinuousFrame Q 𝒢 V)
    (hg : Continuous G) (hr : 0 ≤ r) (hu : 0 ≤ u) :
    Integrable (fun z => G (paired i U V r u z)) (P.prod Q) := by
  have hX (a b : Fin n) : Measurable (fun x => U r x a b) :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (Uniqueness.read_meas p hr))
  have hY (a b : Fin 1) : Measurable (fun x => V u x a b) :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (Uniqueness.read_meas q hu))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact (integrable_const C).mono' (frame_eval (X := paired i U V r u)
    (turn_meas hX hY) hg).aestronglyMeasurable (Eventually.of_forall fun z => hC _ (mem_univ _))

theorem pair_mean_cont (p : ContinuousFrame P ℱ U) (q : ContinuousFrame Q 𝒢 V)
    (hg : Continuous G) (A : Set (Ω × Γ)) :
    ContinuousOn (fun a : ℝ × ℝ => ∫ z in A, G (paired i U V a.1 a.2 z) ∂P.prod Q)
      (Ici 0 ×ˢ Ici 0) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact continuousOn_of_dominated (bound := fun _ => C)
    (F := fun a : ℝ × ℝ => fun z => G (paired i U V a.1 a.2 z))
    (fun _ ha => (pair_int p q hg ha.1 ha.2).restrict.aestronglyMeasurable)
    (fun _ _ => Eventually.of_forall fun _ => hC _ (mem_univ _))
    (integrable_const _) (ae_restrict_of_ae ((pair_paths p q).mono fun _ hz =>
      hg.comp_continuousOn hz))

end FlagAreas.SkewProduct
