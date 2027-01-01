module

public import FlagAreas.Pinned.Midpoint
public import FlagAreas.Pinned.Condition

/-! Two independent paths conditional on the midpoint. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Pinned

open FlagAreas.Period ProbabilityTheory

variable {n : ℕ} {x y v : Coord n} {b t ε : ℝ}

variable {μ : Measure (Coord n)} {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] {P : Measure Ω} [IsProbabilityMeasure P] {L : Ω → Lift n}

abbrev Joined (n : ℕ) (Ω : Type*) := Point n × Ω × Ω

def join (μ : Measure (Coord n)) (b t : ℝ) (x : Coord n)
    (P : Measure Ω) [IsProbabilityMeasure P] (L : Ω → Lift n) : Measure (Joined n Ω) :=
  midpoint μ b t x ⊗ₘ (half P L ×ₖ half P L)

theorem join_prob [IsFiniteMeasure μ] (ref : Reference μ) (hn : 2 ≤ n)
    (hb : b ≠ 0) (ht : 0 < t) (hx : inside x) :
    IsProbabilityMeasure (join μ b t x P L) := by
  have := midpoint_prob ref hn hb ht hx
  unfold join
  infer_instance

def winding (L : Ω → Lift n) (w : Ω × Ω) :=
  index (L w.1).2 - index (L w.2).2

omit [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] in
theorem winding_eq (L : Ω → Lift n) (k : WindingIndex n) :
    {w | winding L w = k} = ⋃ j, sector L j ×ˢ sector L (j-k) := by
  ext w
  simp only [mem_ofPred_eq,mem_iUnion,mem_prod,sector,mem_cell,winding]
  constructor
  · intro h
    exact ⟨_,rfl,by rw [← h,sub_sub_cancel]⟩
  · rintro ⟨_,rfl,h⟩
    rw [h,sub_sub_cancel]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem winding_meas (hm : Measurable L) (k : WindingIndex n) :
    MeasurableSet {w | winding L w = k} := by
  rw [winding_eq]
  exact MeasurableSet.iUnion fun _ => (sector_meas hm _).prod (sector_meas hm _)

theorem conditional_difference (ref : Reference μ) (hn : 2 ≤ n) (hb : b ≠ 0)
    (ht : 0 < t) (hx : inside x) (hm : Measurable L)
    (hl : P.map L = ((law 0 μ).prod volume).withDensity (density b t x)) (k : WindingIndex n) :
    ∀ᵐ p ∂base μ, heat b t x p ^ 2 * (half P L ×ₖ half P L) p {w | winding L w = k} =
      difference b t x k p := by
  have hd : Pairwise (Function.onFun Disjoint (fun j => sector L j ×ˢ sector L (j-k))) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => disjoint_left.mp (cells_disjoint hij) hi.1 hj.1
  filter_upwards [conditional_sheet ref hn hb ht hx hm hl] with p hp
  rw [winding_eq,Kernel.prod_apply,measure_iUnion hd
    (fun _ => (sector_meas hm _).prod (sector_meas hm _)),← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  rw [Measure.prod_prod,← hp,← hp,sq,mul_mul_mul_comm]

theorem winding_law [IsFiniteMeasure μ] (ref : Reference μ) (hn : 2 ≤ n) (hb : b ≠ 0)
    (ht : 0 < t) (hx : inside x) (hm : Measurable L)
    (hl : P.map L = ((law 0 μ).prod volume).withDensity (density b t x)) (k : WindingIndex n) :
    (join μ b t x P L).real {w | winding L w.2 = k} = loopWeight b (t+t) x k := by
  have hn' : 0 < n := by omega
  have := midpoint_prob ref hn hb ht hx
  have he : {w : Joined n Ω | winding L w.2 = k} = univ ×ˢ {w | winding L w = k} := by ext;simp
  rw [measureReal_def,he,join,Measure.compProd_apply_prod MeasurableSet.univ (winding_meas hm k),
    Measure.restrict_univ,midpoint,lintegral_smul_measure,mid,
    lintegral_withDensity_eq_lintegral_mul _ (heat_meas hn' b t x |>.pow_const 2)
      (Kernel.measurable_coe _ (winding_meas hm k))]
  have hh := lintegral_congr_ae (conditional_difference ref hn hb ht hx hm hl k)
  erw [hh,difference_mass ref hn hb ht hx]
  rw [density,mass,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (turns_nonneg hn hb (add_pos ht ht) hx hx _),
    ENNReal.toReal_ofReal (kernel_pos hn hb (add_pos ht ht) hx hx).le,loopWeight,
    div_eq_mul_inv,mul_comm]

theorem join_ae (ref : Reference μ) (hn : 2 ≤ n) (hb : b ≠ 0)
    (ht : 0 < t) (hx : inside x) (hm : Measurable L)
    (hl : P.map L = ((law 0 μ).prod volume).withDensity (density b t x))
    {A : Ω → Prop} (ha : ∀ᵐ ω ∂P, A ω) :
    ∀ᵐ w ∂join μ b t x P L, A w.2.1 ∧ project (L w.2.1) = w.1 ∧
      A w.2.2 ∧ project (L w.2.2) = w.1 := by
  obtain ⟨s,hs,hs',hs₀⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  have hM := (project_meas n).comp hm
  have hgood : ∀ᵐ p ∂P.map (project ∘ L), ∀ᵐ ω ∂half P L p, ω ∉ s := by
    refine Measure.ae_ae_of_ae_compProd (p := fun z => z.2 ∉ s) ?_
    rw [half,compProd_map_condDistrib hM.aemeasurable measurable_id.aemeasurable]
    apply (ae_map_iff (hM.prodMk measurable_id).aemeasurable
      (show MeasurableSet {z : Point n × Ω | z.2 ∉ s} from measurable_snd hs'.compl)).mpr
    exact ae_iff.mpr (by simpa using hs₀)
  have hmid : midpoint μ b t x ≪ P.map (project ∘ L) := by
    rw [project_law ref hn hb ht hx hm hl]
    exact midpoint_ac (by omega)
  let B (p : Point n) (ω : Ω) := ω ∉ s ∧ project (L ω) = p
  have hh : ∀ᵐ w ∂join μ b t x P L, B w.1 w.2.1 ∧ B w.1 w.2.2 := by
    refine Measure.ae_compProd_of_ae_ae ?_ ?_
    · exact ((measurable_snd.fst hs'.compl).inter
        (measurableSet_eq_fun (hM.comp measurable_snd.fst) measurable_fst)).inter
        ((measurable_snd.snd hs'.compl).inter
        (measurableSet_eq_fun (hM.comp measurable_snd.snd) measurable_fst))
    filter_upwards [hgood.filter_mono hmid.ae_le,(half_endpoint P hm).filter_mono hmid.ae_le] with p hp he
    rw [Kernel.prod_apply]
    exact (Measure.quasiMeasurePreserving_fst.ae (hp.and he)).and
      (Measure.quasiMeasurePreserving_snd.ae (hp.and he))
  filter_upwards [hh] with w hw
  exact ⟨of_not_not fun h => hw.1.1 (hs h),hw.1.2,
    of_not_not fun h => hw.2.1 (hs h),hw.2.2⟩

end FlagAreas.Pinned
