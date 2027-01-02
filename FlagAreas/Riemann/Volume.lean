module

public import FlagAreas.Riemann.Action
public import FlagAreas.Normal.Stationary

/-! Characterization of the quotient volume by isometry invariance. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold

@[expose] public noncomputable section

namespace FlagAreas.Riemann

open FlagAreas.Normal FlagAreas.Atlas
variable {n : ℕ} {A B : Mat n} {U V : Frame n} {W : FullFlag n} {x : Space n}


open MeasureTheory
open scoped ENNReal

theorem orbit_law (W : FullFlag n) : (haar n).map (fun U => act U W) = Normal.volume n := by
  change (haar n).map (flag ∘ (· * rep W)) = _
  rw [← Measure.map_map (flag_measurable n) (measurable_mul_const _),
    Measure.IsMulRightInvariant.map_mul_right_eq_self]
  rfl

theorem average (μ : Measure (FullFlag n)) [IsFiniteMeasure μ] :
    evolve μ (haar n) = μ univ • Normal.volume n := by
  ext E he
  rw [evolve,Measure.map_apply (action_meas n) he,Measure.prod_apply (action_meas n he)]
  have H (W : FullFlag n) : haar n ((fun U => act U W) ⁻¹' E) = Normal.volume n E := by
    have hm : Measurable (fun U => act U W) :=
      (flag_measurable n).comp (measurable_mul_const (rep W))
    rw [← Measure.map_apply hm he,orbit_law]
  change (∫⁻ W, haar n ((fun U => act U W) ⁻¹' E) ∂μ) = _
  simp [H,mul_comm]

theorem volume_unique (μ : Measure (FullFlag n)) [IsFiniteMeasure μ]
    (h : ∀ U : Frame n, μ.map (act U) = μ) :
    μ = μ univ • Normal.volume n := by
  rw [← average]
  ext E he
  rw [evolve,Measure.map_apply (action_meas n) he,
    Measure.prod_apply_symm (action_meas n he)]
  have H (U : Frame n) : μ (act U ⁻¹' E) = μ E := by
    rw [← Measure.map_apply (act_meas U) he,h]
  change _ = ∫⁻ U, μ (act U ⁻¹' E) ∂haar n
  simp [H]

theorem isometry_invariant (μ : Measure (FullFlag n)) [IsProbabilityMeasure μ]
    (h : ∀ e : FullFlag n ≃ᵢ FullFlag n, μ.map e = μ) : μ = Normal.volume n := by
  have H (U : Frame n) : μ.map (act U) = μ := by
    let e : FullFlag n ≃ᵢ FullFlag n :=
      ⟨⟨act U,act U⁻¹,act_inv U,fun W => by simpa using act_inv U⁻¹ W⟩,isometry U⟩
    exact h e
  simpa using volume_unique μ H


theorem ball_mass (W Y : FullFlag n) (r : ℝ≥0∞) :
    Normal.volume n (Metric.eball W r) = Normal.volume n (Metric.eball Y r) := by
  let U := rep Y * (rep W)⁻¹
  have he : act U W = Y := by simp [U,act]
  have H := (isometry U).preimage_eball W r
  rw [he] at H
  rw [← H,← Measure.map_apply (act_meas U) Metric.isOpen_eball.measurableSet,volume_act]

theorem ball_pos (W : FullFlag n) {r : ℝ≥0∞} (hr : 0 < r) :
    0 < Normal.volume n (Metric.eball W r) := by
  rw [Normal.volume,Measure.map_apply (flag_measurable n) Metric.isOpen_eball.measurableSet]
  apply IsOpen.measure_pos (haar n) (Metric.isOpen_eball.preimage (flag_continuous n))
  exact ⟨rep W,by rw [mem_preimage,flag_rep];exact Metric.mem_eball_self hr⟩



variable {μ ν : Measure (FullFlag n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def uniform (μ : Measure (FullFlag n)) :=
  ∀ W Y : FullFlag n, ∀ r : ℝ≥0∞, μ (Metric.eball W r) = Normal.volume n (Metric.eball Y r)

theorem closed_le (hm : uniform μ) (hn : uniform ν) {K : Set (FullFlag n)} (hk : IsClosed K) :
    μ K ≤ ν K := by
  have H := tendsto_measure_cthickening_of_isClosed (μ := ν) ⟨1,one_pos,measure_ne_top _ _⟩ hk
  apply ge_of_tendsto (H.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with δ (hd : 0 < δ)
  let r := ENNReal.ofReal δ
  let c := Normal.volume n (Metric.eball (flag 1) r)
  let A := {p : FullFlag n × FullFlag n | edist p.1 p.2 < r}
  let D := Metric.cthickening δ K
  have ha : MeasurableSet A := measurableSet_lt (measurable_fst.edist measurable_snd)
    measurable_const
  have hd' : MeasurableSet D := Metric.isClosed_cthickening.measurableSet
  have h1 : (μ.prod ν) (A ∩ Prod.fst ⁻¹' K) = c * μ K := by
    rw [Measure.prod_apply (ha.inter (measurable_fst hk.measurableSet))]
    have he (W : FullFlag n) : ν (Prod.mk W ⁻¹' (A ∩ Prod.fst ⁻¹' K)) =
        K.indicator (fun _ => c) W := by
      by_cases hw : W ∈ K
      · rw [indicator_of_mem hw]
        convert hn W (flag 1) r using 2
        ext Y
        simp [A,hw,Metric.mem_eball,edist_comm]
      rw [indicator_of_notMem hw,show Prod.mk W ⁻¹' (A ∩ Prod.fst ⁻¹' K) = ∅ by ext;simp [hw],measure_empty]
    simp_rw [he]
    rw [lintegral_indicator hk.measurableSet,setLIntegral_const]
  have h2 : (μ.prod ν) (A ∩ Prod.snd ⁻¹' D) = c * ν D := by
    rw [Measure.prod_apply_symm (ha.inter (measurable_snd hd'))]
    have he (W : FullFlag n) : μ ((fun Y => (Y,W)) ⁻¹' (A ∩ Prod.snd ⁻¹' D)) =
        D.indicator (fun _ => c) W := by
      by_cases hw : W ∈ D
      · rw [indicator_of_mem hw]
        convert hm W (flag 1) r using 2
        ext Y
        simp [A,hw,Metric.mem_eball]
      rw [indicator_of_notMem hw,show (fun Y => (Y,W)) ⁻¹' (A ∩ Prod.snd ⁻¹' D) = ∅ by ext;simp [hw],measure_empty]
    simp_rw [he]
    rw [lintegral_indicator hd',setLIntegral_const]
  have hc : 0 < c := ball_pos _ (ENNReal.ofReal_pos.mpr hd)
  apply (ENNReal.mul_le_mul_iff_right hc.ne' (measure_ne_top _ _)).mp
  rw [← h1,← h2]
  apply measure_mono
  rintro ⟨X,Y⟩ ⟨hxy,hx⟩
  exact ⟨hxy,Metric.mem_cthickening_of_edist_le Y X δ K hx ((edist_comm _ _).le.trans
    (show edist X Y < r from hxy).le)⟩



theorem volume_isometry (e : FullFlag n ≃ᵢ FullFlag n) :
    (Normal.volume n).map e = Normal.volume n := by
  have he : Measurable e := e.continuous.measurable
  have := (Measure.isProbabilityMeasure_map_iff he.aemeasurable (μ := Normal.volume n)).mpr
    inferInstance
  have hm : uniform ((Normal.volume n).map e) := by
    intro W Y r
    rw [Measure.map_apply he Metric.isOpen_eball.measurableSet,e.preimage_eball]
    exact ball_mass _ _ _
  have hn : uniform (Normal.volume n) := ball_mass
  refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans
    borel_eq_generateFrom_isClosed) isPiSystem_isClosed ?_ (by simp)
  intro K hk
  exact le_antisymm (closed_le hm hn hk) (closed_le hn hm hk)

theorem volume_iff (μ : Measure (FullFlag n)) [IsProbabilityMeasure μ] :
    μ = Normal.volume n ↔ ∀ e : FullFlag n ≃ᵢ FullFlag n, μ.map e = μ :=
  ⟨fun h => h.symm ▸ volume_isometry, isometry_invariant μ⟩

end FlagAreas.Riemann
