module

public import FlagAreas.StrongRadial.Version
public import FlagAreas.Normal.Pair
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Initial masses and stopped driver histories as canonical input data. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongRadial

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P]
    {c : Rates n}

open ProbabilityTheory

variable {a d R T : ℝ} {V : ℝ → Ω → Coord n}

open scoped FlagAreas.Normal

abbrev Input (n : ℕ) := Coord n × (ℝ≥0 → Axes n → ℝ)

def input (W : Ω → Coord n) (B : Noise n Ω) (x : Ω) : Input n :=
  (W x,fun s i => if i.1 < i.2 then B i.1 i.2 s x else 0)

def stop (t : ℝ≥0) (z : Input n) : Input n := (z.1,fun s => z.2 (min s t))

theorem cut_meas (t : ℝ≥0) : Measurable (stop (n := n) t) :=
  measurable_fst.prodMk (Measurable.of_eval fun s =>
    (measurable_pi_apply (min s t)).comp measurable_snd)

theorem cut_stop {s t : ℝ≥0} (hs : s ≤ t) (z : Input n) :
    stop s (stop t z) = stop s z := by
  simp [stop,min_assoc,min_eq_left hs]

variable {W : Ω → Coord n}

omit [IsProbabilityMeasure P] in
theorem input_meas (h : Measurable[ℱ 0] W) (b : Brownian P ℱ B c) :
    Measurable (input W B) := by
  refine (h.mono (ℱ.le _) le_rfl).prodMk (Measurable.of_eval fun s => Measurable.of_eval fun i => ?_)
  by_cases e : i.1 < i.2
  · simp only [e,↓reduceIte]
    exact (b.adapted i.1 i.2 s s.coe_nonneg).mono (ℱ.le _) le_rfl
  · simp only [e,↓reduceIte];exact measurable_const

omit [IsProbabilityMeasure P] in
theorem cut_input (h : Measurable[ℱ 0] W) (b : Brownian P ℱ B c) (t : ℝ≥0) :
    Measurable[ℱ t] (stop t ∘ input W B) := by
  have K (s : ℝ≥0) (i : Axes n) :
      Measurable[ℱ t] (B i.1 i.2 (min s t)) := by
    have H := b.adapted i.1 i.2 (↑(min s t) : ℝ) (min s t).coe_nonneg
    rw [Real.toNNReal_coe] at H
    exact H.mono (ℱ.mono (min_le_right _ _)) le_rfl
  let _ := ℱ t
  exact (h.mono (ℱ.mono bot_le) le_rfl).prodMk
    (Measurable.of_eval fun s => Measurable.of_eval fun i => by
      by_cases e : i.1 < i.2
      · simp only [input,e,↓reduceIte];exact K s i
      · simp only [input,e,↓reduceIte];exact measurable_const)

abbrev info (W : Ω → Coord n) (B : Noise n Ω) (t : ℝ≥0) :=
  MeasurableSpace.comap (stop t ∘ input W B) inferInstance

omit m in
theorem info_mono (W : Ω → Coord n) (B : Noise n Ω) : Monotone (info W B) := by
  intro s t ht
  let _ := info W B t
  have H : Measurable (stop t ∘ input W B) := Measurable.of_comap_le le_rfl
  have K := (cut_meas s).comp H
  rw [Function.comp_def (stop s),show (fun x => stop s ((stop t ∘ input W B) x)) =
    stop s ∘ input W B from funext fun _ => cut_stop ht _] at K
  exact K.comap_le

theorem factor (p : Solution P ℱ X B c) (ht : 0 ≤ t) :
    ∃ f : Input n → Coord n, Measurable f ∧ X t =ᵐ[P] f ∘ stop t.toNNReal ∘ input (X 0) B := by
  have H (s) : info (X 0) B s ≤ ℱ s := (cut_input p.initial_meas p.brownian s).comap_le
  let G : Filtration ℝ≥0 m := ⟨_,info_mono (X 0) B,fun s => (H s).trans (ℱ.le _)⟩
  have hb : Upper G B := by
    intro i j hij s hs
    let _ := G s.toNNReal
    have h : Measurable (stop s.toNNReal ∘ input (X 0) B) := Measurable.of_comap_le le_rfl
    have he := (measurable_pi_apply (i,j)).comp ((measurable_pi_apply s.toNNReal).comp h.snd)
    simpa only [Function.comp_def,stop,input,min_self,Real.coe_toNNReal _ hs,hij,↓reduceIte] using he
  have h0 : Measurable[G 0] (X 0) := by
    let _ := G 0
    have h : Measurable (stop 0 ∘ input (X 0) B) := Measurable.of_comap_le le_rfl
    exact h.fst
  obtain ⟨Z,hz,eq⟩ := version p (𝒢 := G) H hb h0 ht
  change Measurable[info (X 0) B t.toNNReal] Z at hz
  unfold info at hz
  obtain ⟨f,hf,rfl⟩ := hz.exists_eq_measurable_comp
  exact ⟨f,hf,eq⟩

open Construction Construction.Dyadic

theorem solution_map (p : Solution P ℱ X B c) :
    ∃ f : ℝ → Input n → Coord n, (∀ t, Measurable (f t)) ∧
      ∀ᵐ x ∂P, ∀ t, 0 ≤ t → X t x = f t (stop t.toNNReal (input (X 0) B x)) := by
  choose g hg eg using fun k j => factor p (t := Dyadic.point k j)
    (by unfold Dyadic.point; positivity)
  let F := fun t k z => g k (idx k t) (stop (sample k t).toNNReal z)
  refine ⟨fun t z i => limsup (fun k => F t k z i) atTop,
    fun t => Measurable.of_eval fun i => Measurable.limsup
      (f := fun k z => F t k z i) fun k =>
        (measurable_pi_apply i).comp ((hg k _).comp (cut_meas _)),?_⟩
  filter_upwards [p.paths,ae_all_iff.mpr fun k => ae_all_iff.mpr (eg k)] with x hx he t ht
  have hs : Tendsto (fun k => sample k t) atTop (𝓝[Ici 0] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨sample_limit ht,.of_forall fun k => (sample_bounds k ht).1.1⟩
  have ht' : Tendsto (fun k => F t k (stop t.toNNReal (input (X 0) B x))) atTop
      (𝓝 (X t x)) := by
    refine ((hx.1 t ht).tendsto.comp hs).congr (fun k => ?_)
    unfold F
    rw [cut_stop (Real.toNNReal_mono (sample_bounds k ht).1.2)]
    exact he k (idx k t)
  exact funext fun i => ((tendsto_pi_nhds.mp ht' i).limsup_eq).symm

end FlagAreas.StrongRadial
