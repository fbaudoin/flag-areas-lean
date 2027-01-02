module

public import FlagAreas.Return.Paths
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.ConditionalProbability

/-! Conditional path measures and closed-set estimates in the uniform topology. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Return

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge Spectral
open scoped FlagAreas.Normal
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}


variable {A : Set (Pinned.Path n)} {E : Set (ℝ≥0 → Row n)} {D : Set (Row n)}
    [IsProbabilityMeasure R]
open Doob (Past history observed)

variable {T : ℝ} {ι : Type*} {l : Filter ι} {B : ι → Set (Row n)}
    {F : SamplePair n → Window n T} {K : Set (Window n T)}


open Classical in
def conditioned (R : Measure (Pinned.Path n)) [IsProbabilityMeasure R]
    (T : ℝ) (D : Set (Row n)) : ProbabilityMeasure (Window n T) :=
  if h : R (position T ⁻¹' D) = 0 then ⟨R.map (window T),(Measure.isProbabilityMeasure_map_iff
    (window_meas _).aemeasurable).mpr inferInstance⟩
  else
    have := cond_isProbabilityMeasure h
    ⟨(ProbabilityTheory.cond R (position T ⁻¹' D)).map (window T),
      (Measure.isProbabilityMeasure_map_iff (window_meas _).aemeasurable).mpr inferInstance⟩

theorem conditioned_apply (hD : MeasurableSet D) (h : R (position T ⁻¹' D) ≠ 0)
    (hK : MeasurableSet K) :
    (conditioned R T D : Measure _).real K =
    R.real (position T ⁻¹' D ∩ window T ⁻¹' K) / R.real (position T ⁻¹' D) := by
  unfold conditioned
  erw [dite_eq_right h]
  simp only [ProbabilityMeasure.coe_mk,Measure.real,
    Measure.map_apply (window_meas T) hK,cond_apply ((Doob.pos_meas T) hD),
    ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]

theorem stopped_upper {P : Measure (SamplePair n)} [IsProbabilityMeasure P]
    (hF : Measurable F) (hT : 0 ≤ T) (hK : IsClosed K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, P.real ((stopped hT (T-shortTime k) ∘ F) ⁻¹' K) ≤
      (P.map F).real K + ε := by
  let G (k : ℕ) := (stopped hT (T-shortTime k) ∘ F) ⁻¹' K
  have H := Area.rare (P := P) (B := fun k => G k \ F ⁻¹' K)
    (fun k => (((stopped_meas _ _).comp hF) hK.measurableSet).diff (hF hK.measurableSet))
    (by
      refine ae_of_all _ fun w => ?_
      by_cases hw : F w ∈ K
      · exact Eventually.of_forall fun _ h => h.2 hw
      filter_upwards [(stopped_limit hT (F w)).eventually (hK.isOpen_compl.mem_nhds hw)]
        with k hk using fun h => hk h.1)
  rw [Measure.real,Measure.map_apply hF hK.measurableSet]
  filter_upwards [H.eventually (gt_mem_nhds he)] with k hk
  exact (measureReal_mono (show G k ⊆ (F ⁻¹' K) ∪ (G k \ F ⁻¹' K) by grind)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hk.le))



theorem compare_windows {a δ : ℝ≥0} (ha : T = (a:ℝ)+a) (hd : δ ≤ a)
    {η c : ℝ} (he : 0 < η) (hD : MeasurableSet D) (h : R (position T ⁻¹' D) ≠ 0)
    (hK : MeasurableSet K)
    (hc : R.real (position T ⁻¹' D ∩ backward a ⁻¹' fast δ (η/2)) ≤
      c * R.real (position T ⁻¹' D)) :
    (conditioned R T D : Measure _).real K ≤ c +
      R.real (position T ⁻¹' D ∩ window (T-δ) ⁻¹' Metric.cthickening η K) /
        R.real (position T ⁻¹' D) := by
  subst T
  rw [conditioned_apply hD h hK]
  have hp : 0 < R.real (position ((a:ℝ)+a) ⁻¹' D) := ENNReal.toReal_pos h (measure_ne_top _ _)
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  refine le_trans ?_ (add_le_add hc le_rfl)
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  rintro γ ⟨hg,hg'⟩
  by_cases H : backward a γ ∈ fast δ (η/2)
  · exact Or.inl ⟨hg,H⟩
  exact Or.inr ⟨hg,Metric.mem_cthickening_of_dist_le _ _ _ _ hg'
    ((window_close hd (half_pos he) γ H).trans (add_halves η).le)⟩


theorem upper [l.NeBot] [IsFiniteMeasure μ] (ref : Reference μ)
    (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (ht : 0 < T) (h : Shrinks l B z)
    (hF : realization T F (bridge μ b T z R)) (hK : IsClosed K)
    {η : ℝ} (he : 0 < η) :
    limsup (fun i => (conditioned R T (B i) : Measure _).real K) l ≤
      ((bridge μ b T z R).map F).real (Metric.cthickening η K) := by
  let a : ℝ≥0 := ⟨T/2,(half_pos ht).le⟩
  have ha : 0 < a := half_pos ht
  have hat : T = (a:ℝ)+a := (add_halves T).symm
  have := (p.loop_law ref hn hb hz.2 (Doob.nonzero hz) ht).probability
  let L := Metric.cthickening η K
  have hL : IsClosed L := Metric.isClosed_cthickening
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨c,hc,H⟩ := tail hn hb p hz ha (half_pos he)
  obtain ⟨k,hk,hk',hd,Hk⟩ := (H.and ((hc.eventually (gt_mem_nhds h3)).and
    ((short_limit.eventually (gt_mem_nhds ha)).and
      (stopped_upper (P := bridge μ b T z R) hF.1 ht.le hL h3)))).exists
  have hs : 0 ≤ T-shortTime k := sub_nonneg.mpr (le_trans
    (show (shortTime k : ℝ) ≤ a from hd.le) (by rw [hat];simp))
  have hs' : T-shortTime k < T := sub_lt_self _ (by unfold shortTime;positivity)
  have G := window_limit ref hn hb p hz hs hs' h hF hL.measurableSet
  refine limsup_le_of_le (isCoboundedUnder_le_of_le l (x := 0)
    fun _ => measureReal_nonneg) ?_
  filter_upwards [eventual_return hn hb p hz ht h,
    G.eventually (gt_mem_nhds (lt_add_of_pos_right _ h3))] with i hi hi'
  have Hc := hk (B i) (h.meas i)
  rw [← hat] at Hc
  refine (compare_windows hat hd.le he (h.meas i) hi hK.measurableSet Hc).trans ?_
  exact (add_le_add hk'.le hi'.le).trans (by unfold L at *;linarith)


def pathLaw {P : Measure (SamplePair n)} (hP : IsProbabilityMeasure P)
    (hF : Measurable F) : ProbabilityMeasure (Window n T) :=
  ⟨P.map F,(Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr hP⟩

/-- Weak convergence on the entire closed time interval with its uniform path metric. -/
theorem weak [l.IsCountablyGenerated] [IsFiniteMeasure μ] (ref : Reference μ)
    (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (ht : 0 < T) (h : Shrinks l B z)
    (hF : realization T F (bridge μ b T z R)) :
    Tendsto (fun i => conditioned R T (B i)) l
      (𝓝 (pathLaw (p.loop_law ref hn hb hz.2 (Doob.nonzero hz) ht).probability hF.1)) := by
  rcases l.eq_or_neBot with hl|hl
  · simp [hl]
  apply tendsto_of_forall_isClosed_limsup_real_le'
  intro K hK
  have := (p.loop_law ref hn hb hz.2 (Doob.nonzero hz) ht).probability
  let Q := (bridge μ b T z R).map F
  have H := tendsto_measure_cthickening_of_isClosed (μ := Q)
    ⟨1,one_pos,measure_ne_top _ _⟩ hK
  have G := (ENNReal.tendsto_toReal (measure_ne_top Q K)).comp H
  exact ge_of_tendsto (G.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_mem_nhdsWithin.mono fun _ he => upper ref hn hb p hz ht h hF hK he)

/-- A single pinned law works for all shrinking neighborhoods of the initial point. -/
theorem sphere (hn : 2 ≤ n) (hb : b ≠ 0) (hz : z ∈ regularSphere n) (ht : 0 < T) :
    ∃ (R : ProbabilityMeasure (Pinned.Path n)) (P : Measure (SamplePair n))
      (F : SamplePair n → Window n T), Source b z R ∧
      ∃ (q : LoopLaw P b T z) (hF : realization T F P),
        ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {B : ι → Set (Row n)},
          Shrinks l B z → Tendsto (fun i => conditioned R T (B i)) l
            (𝓝 (pathLaw q.probability hF.1)) := by
  obtain ⟨μ,hμ,ref⟩ := reference_exists (n := n) (by omega)
  obtain ⟨R,p⟩ := source_exists hn hb hz.2 (Doob.nonzero hz)
  have q := p.loop_law ref hn hb hz.2 (Doob.nonzero hz) ht
  obtain ⟨F,hF⟩ := realize q
  exact ⟨R,_,F,p,q,hF,fun h => weak ref hn hb p hz ht h hF⟩

end FlagAreas.Return
