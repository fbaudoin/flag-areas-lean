module

public import FlagAreas.Loop.Cells
public import FlagAreas.Loop.Average

/-! Local limits for each winding class and their union. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Loop

open FlagAreas.Period ProbabilityTheory

variable {n : ℕ} {x y v : Coord n} {b t ε : ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Coord n} {Z : Ω → State n} {F : State n → Coord n → ℂ}
    {Q : ℝ → ProbabilityMeasure (Coord n)} {μ : Measure (Coord n)}

open Metric

def near (X : Ω → Coord n) (Z : Ω → State n) (x : Coord n) (ε : ℝ) :=
  X ⁻¹' ball x ε ∩ (revolutions ∘ Z) ⁻¹' allSlabs n ε

theorem near_limit (ref : Reference μ) (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (H : Winding.Exact b t x Q F) (p : Winding.Estimate P X Z F b t)
    (hQ : (Q t : Measure _) = P.map X) :
    Tendsto (fun ε => P.real (near X Z x ε) / size μ x ε)
      (𝓝[>] 0) (𝓝 (Period.kernel b t x x 0)) := by
  have hn' : 0 < n := by omega
  have hm : Measurable (fun z : Coord n × Coord n => Period.kernel b t x z.1 z.2) := by
    refine Complex.continuous_re.measurable.comp (Measurable.tsum (f := fun k (z : Coord n × Coord n) =>
      coefficient b t x z.1 k * mFourier (-k) (wrap z.2)) fun k => ?_)
    exact (coeff_meas hn' b t measurable_const measurable_fst k).mul
      ((mFourier (-k)).continuous.comp ((wrap_cont n).comp continuous_snd)).measurable
  refine (average_limit ref hn' hx (kernel_cont hn hb ht hx) hm).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num)] with ε hε
  rw [near,rectangle ref hn hb ht hx H p hQ (all_meas n ε) measurableSet_ball]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ref.law_inside 0)] with y hy
  exact (all_integral hn hb ht hx hy hε.2.le).symm

theorem class_limit (ref : Reference μ) (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (H : Winding.Exact b t x Q F) (p : Winding.Estimate P X Z F b t)
    (hQ : (Q t : Measure _) = P.map X) (k : WindingIndex n) :
    Tendsto (fun ε => P.real (near X Z x ε ∩ {ω | index (revolutions (Z ω)) = k}) / size μ x ε)
      (𝓝[>] 0) (𝓝 (turns b t x x (grid k))) := by
  have hn' : 0 < n := by omega
  have h := average_limit ref hn' hx (sheet_cont hn hb ht hx k)
    (turns_meas hn' b t measurable_const measurable_fst (measurable_snd.add measurable_const))
  simp only [zero_add] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num)] with ε hε
  have he : near X Z x ε ∩ {ω | index (revolutions (Z ω)) = k} =
      X ⁻¹' ball x ε ∩ (revolutions ∘ Z) ⁻¹' slab k ε := by
    ext ω
    simp only [near,allSlabs,mem_inter_iff,mem_preimage,Function.comp_apply,mem_iUnion,mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h,⟨j,hj⟩⟩,hk⟩
      rw [← hk,index_eq hε.2.le j hj]
      exact ⟨h,hj⟩
    · exact fun ⟨h,hk⟩ => ⟨⟨h,k,hk⟩,index_eq hε.2.le _ hk⟩
  rw [he,rectangle ref hn hb ht hx H p hQ (slab_meas ε k) measurableSet_ball]
  simp_rw [slab_integral]

theorem ratio_limit (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (H : Winding.Exact b t x Q F) (p : Winding.Estimate P X Z F b t)
    (hQ : (Q t : Measure _) = P.map X) :
    (∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < P.real (near X Z x ε)) ∧
    ∀ k, Tendsto (fun ε =>
      P.real (near X Z x ε ∩ {ω | index (revolutions (Z ω)) = k}) / P.real (near X Z x ε))
      (𝓝[>] 0) (𝓝 (loopWeight b t x k)) := by
  obtain ⟨μ,_,ref⟩ := reference_exists (show 0 < n by omega)
  have he := near_limit ref hn hb ht hx H p hQ
  have hp := kernel_pos hn hb ht hx hx
  constructor
  · filter_upwards [he.eventually (lt_mem_nhds hp),self_mem_nhdsWithin] with ε h hε
    exact (div_pos_iff_of_pos_right (size_pos ref (by omega) hx hε)).mp h
  intro k
  refine ((class_limit ref hn hb ht hx H p hQ k).div he hp.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact div_div_div_cancel_right₀ (size_pos ref (by omega) hx hε).ne' _ _

end FlagAreas.Loop
