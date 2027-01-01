module

public import FlagAreas.Strong.Smaller
public import FlagAreas.Normal.Pair
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Initial frames and stopped driver histories as canonical input data. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Strong

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {B : Noise n Ω}
    {s t : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P]
    {c : Rates n}

open ProbabilityTheory

variable {a d R T : ℝ} {V : ℝ → Ω → Frame n}

open scoped FlagAreas.Normal

abbrev Input (n : ℕ) := Frame n × (ℝ≥0 → Axes n → ℝ)

def input (W : Ω → Frame n) (B : Noise n Ω) (x : Ω) : Input n :=
  (W x,fun s i => B i.1 i.2 s x)

def cut (t : ℝ≥0) (z : Input n) : Input n := (z.1,fun s => z.2 (min s t))

theorem cut_meas (t : ℝ≥0) : Measurable (cut (n := n) t) :=
  measurable_fst.prodMk (Measurable.of_eval fun s =>
    (measurable_pi_apply (min s t)).comp measurable_snd)

theorem cut_cut {s t : ℝ≥0} (hs : s ≤ t) (z : Input n) :
    cut s (cut t z) = cut s z := by
  simp [cut,min_assoc,min_eq_left hs]

variable {W : Ω → Frame n}

omit [IsProbabilityMeasure P] in
theorem input_meas (h : Measurable[ℱ 0] W) (b : Brownian P ℱ B c) :
    Measurable (input W B) := by
  refine (h.mono (ℱ.le _) le_rfl).prodMk (Measurable.of_eval fun s => Measurable.of_eval fun i => ?_)
  exact (b.adapted i.1 i.2 s s.coe_nonneg).mono (ℱ.le _) le_rfl

omit [IsProbabilityMeasure P] in
theorem cut_input (h : Measurable[ℱ 0] W) (b : Brownian P ℱ B c) (t : ℝ≥0) :
    Measurable[ℱ t] (cut t ∘ input W B) := by
  have K (s : ℝ≥0) (i : Axes n) :
      Measurable[ℱ t] (B i.1 i.2 (min s t)) := by
    have H := b.adapted i.1 i.2 (↑(min s t) : ℝ) (min s t).coe_nonneg
    rw [Real.toNNReal_coe] at H
    exact H.mono (ℱ.mono (min_le_right _ _)) le_rfl
  let _ := ℱ t
  exact (h.mono (ℱ.mono bot_le) le_rfl).prodMk
    (Measurable.of_eval fun s => Measurable.of_eval (K s))

abbrev info (W : Ω → Frame n) (B : Noise n Ω) (t : ℝ≥0) :=
  MeasurableSpace.comap (cut t ∘ input W B) inferInstance

omit m in
theorem info_mono (W : Ω → Frame n) (B : Noise n Ω) : Monotone (info W B) := by
  intro s t ht
  let _ := info W B t
  have H : Measurable (cut t ∘ input W B) := Measurable.of_comap_le le_rfl
  have K := (cut_meas s).comp H
  rw [Function.comp_def (cut s),show (fun x => cut s ((cut t ∘ input W B) x)) =
    cut s ∘ input W B from funext fun _ => cut_cut ht _] at K
  exact K.comap_le

theorem factor (p : ContinuousFrame P ℱ U) (b : Brownian P ℱ B c)
    (u : Ito P U B a) (L : Probe n) (ht : 0 ≤ t) :
    ∃ f : Input n → ℝ, Measurable f ∧ obs U L t =ᵐ[P] f ∘ cut t.toNNReal ∘ input (U 0) B := by
  have hw : Measurable[ℱ 0] (U 0) := by
    have H := (frame_observed p 0 le_rfl).measurable
    rw [Real.toNNReal_zero] at H
    exact H
  have H (s) : info (U 0) B s ≤ ℱ s := (cut_input hw b s).comap_le
  let G : Filtration ℝ≥0 m := ⟨_,info_mono (U 0) B,fun s => (H s).trans (ℱ.le _)⟩
  have hb (i j : Fin n) (s : ℝ) (hs : 0 ≤ s) : Measurable[G s.toNNReal] (B i j s) := by
    let _ := G s.toNNReal
    have h : Measurable (cut s.toNNReal ∘ input (U 0) B) := Measurable.of_comap_le le_rfl
    have he := (measurable_pi_apply (i,j)).comp ((measurable_pi_apply s.toNNReal).comp h.snd)
    simpa only [Function.comp_def,cut,input,min_self,Real.coe_toNNReal _ hs] using he
  have h0 (L : Probe n) : Measurable[G 0] (obs U L 0) := by
    let _ := G 0
    have h : Measurable (cut 0 ∘ input (U 0) B) := Measurable.of_comap_le le_rfl
    exact (L.continuous.comp continuous_subtypeVal).measurable.comp h.fst
  obtain ⟨Z,hz,eq⟩ := probe_version p b u (𝒢 := G) H hb h0 L ht
  change Measurable[info (U 0) B t.toNNReal] Z at hz
  unfold info at hz
  obtain ⟨f,hf,rfl⟩ := hz.exists_eq_measurable_comp
  exact ⟨f,hf,eq⟩


open Construction Construction.Dyadic

theorem scalar_map (p : ContinuousFrame P ℱ U) (b : Brownian P ℱ B c)
    (u : Ito P U B a) (L : Probe n) :
    ∃ f : ℝ → Input n → ℝ, (∀ t, Measurable (f t)) ∧
      ∀ᵐ x ∂P, ∀ t, 0 ≤ t → obs U L t x = f t (cut t.toNNReal (input (U 0) B x)) := by
  have H (k j : ℕ) := factor p b u L (t := Dyadic.point k j)
    (by unfold Dyadic.point; positivity)
  choose g hg eg using H
  let F := fun t k z => g k (idx k t) (cut (sample k t).toNNReal z)
  refine ⟨fun t z => limsup (fun k => F t k z) atTop,
    fun t => Measurable.limsup (f := F t) fun k => (hg k _).comp (cut_meas _),?_⟩
  filter_upwards [p.paths,ae_all_iff.mpr fun k => ae_all_iff.mpr (eg k)] with x hx he t ht
  have hs : Tendsto (fun k => sample k t) atTop (𝓝[Ici 0] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨sample_limit ht,.of_forall fun k => (sample_bounds k ht).1.1⟩
  have ht' : Tendsto (fun k => F t k (cut t.toNNReal (input (U 0) B x))) atTop
      (𝓝 (obs U L t x)) := by
    refine ((L.continuous.comp continuous_subtypeVal).continuousAt.tendsto.comp
      ((hx t ht).tendsto.comp hs)).congr (fun k => ?_)
    unfold F
    rw [cut_cut (Real.toNNReal_mono (sample_bounds k ht).1.2)]
    exact he k (idx k t)
  exact ht'.limsup_eq.symm

def evaluate (f : ℝ → Input n → Frame n) (W : Ω → Frame n) (B : Noise n Ω)
    (t : ℝ) (x : Ω) := f t (cut t.toNNReal (input W B x))

/-- The same measurable function of stopped data recovers the solution at all times. -/
theorem solution_map (p : ContinuousFrame P ℱ U) (b : Brownian P ℱ B c) (u : Ito P U B a) :
    ∃ f : ℝ → Input n → Frame n, (∀ t, Measurable (f t)) ∧
      ∀ᵐ x ∂P, ∀ t, 0 ≤ t → U t x = evaluate f (U 0) B t x := by
  let E := fun i j : Fin n => (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  choose r hr er using fun i j => scalar_map p b u (Complex.reCLM.comp (E i j))
  choose v hv ev using fun i j => scalar_map p b u (Complex.imCLM.comp (E i j))
  let G := fun t (z : Input n) i j => (⟨r i j t z,v i j t z⟩ : ℂ)
  have mg (t) : Measurable (G t) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    have hc : Continuous (fun z : ℝ × ℝ => (⟨z.1,z.2⟩ : ℂ)) := by
      exact Complex.equivRealProdCLM.symm.continuous
    exact hc.measurable.comp ((hr i j t).prodMk (hv i j t))
  obtain ⟨F,hF,eF⟩ := (Normal.entry_embedding n).exists_measurable_extend
    (measurable_id (α := Frame n)) (fun _ => ⟨1⟩)
  refine ⟨fun t => F ∘ G t,fun t => hF.comp (mg t),?_⟩
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (er i),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (ev i)] with x hx hy t ht
  have eq : Symmetry.entries (U t x) = G t (cut t.toNNReal (input (U 0) B x)) :=
    funext fun i => funext fun j => Complex.ext (hx i j t ht) (hy i j t ht)
  unfold evaluate
  dsimp only [Function.comp_apply]
  rw [← eq]
  exact (congrFun eF (U t x)).symm

end FlagAreas.Strong
