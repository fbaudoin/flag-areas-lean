module

public import FlagAreas.Pinned.Endpoint

/-! The density of each winding class relative to the radial and torus law. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Pinned

open FlagAreas.Period ProbabilityTheory

variable {n : ℕ} {x y v : Coord n} {b t ε : ℝ}

open Loop

abbrev Lift (n : ℕ) := Coord n × Coord n
abbrev Point (n : ℕ) := Coord n × Torus n

def project : Lift n → Point n := Prod.map id wrap

theorem project_meas (n : ℕ) : Measurable (project (n := n)) :=
  measurable_fst.prodMk ((wrap_cont n).measurable.comp measurable_snd)

def base (μ : Measure (Coord n)) := (law 0 μ).prod (volume : Measure (Torus n))

def density (b t : ℝ) (x : Coord n) (p : Lift n) :=
  ENNReal.ofReal (turns b t x p.1 p.2)

def sheet (b t : ℝ) (x : Coord n) (k : WindingIndex n) (p : Point n) :=
  density b t x (p.1,Period.repr p.2 + grid k)

def heat (b t : ℝ) (x : Coord n) (p : Point n) :=
  ENNReal.ofReal (wrapped b t x p.1 p.2).re

theorem sheet_meas (hn : 0 < n) (b t : ℝ) (x : Coord n) (k : WindingIndex n) :
    Measurable (sheet b t x k) :=
  (turns_meas hn b t measurable_const measurable_fst
    (((repr_meas n).comp measurable_snd).add measurable_const)).ennreal_ofReal

theorem heat_meas (hn : 0 < n) (b t : ℝ) (x : Coord n) :
    Measurable (heat b t x) := by
  refine Measurable.ennreal_ofReal (Complex.continuous_re.measurable.comp
    (Measurable.tsum (f := fun k (p : Point n) =>
      coefficient b t x p.1 k * mFourier (-k) p.2) fun k => ?_))
  exact (coeff_meas hn b t measurable_const measurable_fst k).mul
    ((mFourier (-k)).continuous.measurable.comp measurable_snd)

theorem sheet_sum (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (p : Point n) (hp : inside p.1) :
    ∑' k, sheet b t x k p = heat b t x p := by
  have H := pointwise hn hb ht hx hp (Period.repr p.2)
  rw [Period.kernel,wrap_repr] at H
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => turns_nonneg hn hb ht hx hp _)
    H.summable).symm.trans (congrArg ENNReal.ofReal H.tsum_eq)

variable {μ : Measure (Coord n)} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Ω → Lift n}

theorem cell_law (ref : Reference μ) (hn : 0 < n)
    {f : Lift n → ENNReal} (hf : Measurable f) (hm : Measurable L) (hl : P.map L = ((law 0 μ).prod volume).withDensity f)
    (k : WindingIndex n) :
    (P.restrict {ω | (L ω).2 ∈ cell k}).map (project ∘ L) =
      (base μ).withDensity (fun p => f (p.1,Period.repr p.2 + grid k)) := by
  have := ref.probability 0 hn
  have h := (MeasurePreserving.id (law 0 μ)).prod (cell_preserving k)
  have he : {ω | (L ω).2 ∈ cell k} = L ⁻¹' (univ ×ˢ cell k) := by ext; simp
  have hs : MeasurableSet ((univ : Set (Coord n)) ×ˢ cell k) := MeasurableSet.univ.prod (cell_meas k)
  rw [he,← Measure.map_map (project_meas n) hm,← Measure.restrict_map hm hs,hl,
    restrict_withDensity hs,← Measure.prod_restrict,Measure.restrict_univ]
  ext s hs'
  rw [Measure.map_apply (project_meas n) hs',withDensity_apply _ (project_meas n hs'),
    withDensity_apply _ hs']
  have hp : (base μ) = Measure.map project ((law 0 μ).prod (volume.restrict (cell k))) :=
    h.map_eq.symm
  have hmf : Measurable (fun p : Point n => f (p.1,Period.repr p.2 + grid k)) :=
    hf.comp (measurable_fst.prodMk (((repr_meas n).comp measurable_snd).add measurable_const))
  rw [hp,Measure.restrict_map (project_meas n) hs',
    lintegral_map hmf (project_meas n)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (cell_meas k)))] with p hp'
  have hg := repr_index p.2
  rw [(mem_cell _ _).mp hp'] at hg
  change _ = f (p.1,Period.repr (wrap p.2) + grid k)
  rw [hg]

theorem sheet_law (ref : Reference μ) (hn : 0 < n)
    (hm : Measurable L) (hl : P.map L = ((law 0 μ).prod volume).withDensity (density b t x))
    (k : WindingIndex n) :
    (P.restrict {ω | (L ω).2 ∈ cell k}).map (project ∘ L) =
      (base μ).withDensity (sheet b t x k) := by
  exact cell_law ref hn (turns_meas hn b t measurable_const measurable_fst
    measurable_snd).ennreal_ofReal hm hl k

theorem project_law (ref : Reference μ) (hn : 2 ≤ n) (hb : b ≠ 0)
    (ht : 0 < t) (hx : inside x) (hm : Measurable L)
    (hl : P.map L = ((law 0 μ).prod volume).withDensity (density b t x)) :
    P.map (project ∘ L) = (base μ).withDensity (heat b t x) := by
  have hn' : 0 < n := by omega
  let A (k : WindingIndex n) := {ω | (L ω).2 ∈ cell k}
  have ha (k) : MeasurableSet (A k) := hm.snd (cell_meas k)
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => disjoint_left.mp (cells_disjoint hij) hi hj
  have he : (⋃ k, A k) = univ :=
    eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨index (L ω).2,(mem_cell _ _).mpr rfl⟩
  have h := Measure.restrict_iUnion (μ := P) hd ha
  rw [he,Measure.restrict_univ] at h
  have hg (k) : (P.restrict (A k)).map (project ∘ L) =
      (base μ).withDensity (sheet b t x k) := sheet_law ref hn' hm hl k
  rw [h,Measure.map_sum ((project_meas n).comp hm).aemeasurable]
  simp_rw [hg]
  rw [← withDensity_tsum (sheet_meas hn' b t x)]
  apply withDensity_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ref.law_inside 0)] with p hp
  rw [ENNReal.tsum_apply]
  exact sheet_sum hn hb ht hx p hp

end FlagAreas.Pinned
