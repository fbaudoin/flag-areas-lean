module

public import FlagAreas.Bridge.Continuity
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Probability laws at every interior endpoint via shrinking balls and Lévy convergence. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Bridge

variable {n : ℕ} {u x y : Coord n} {r b t s : ℝ}

open ProbabilityTheory

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Coord n} {Z : Ω → State n} {F : State n → Coord n → ℂ}
    {Q : ℝ → ProbabilityMeasure (Coord n)}

theorem levy {ν : ℕ → ProbabilityMeasure (State n)} {f : State n → ℂ}
    (hc : ContinuousAt f 0)
    (h : ∀ v, Tendsto (fun j => charFun (ν j) v) atTop (𝓝 (f v))) :
    ∃ μ : ProbabilityMeasure (State n), charFun μ = f ∧ Tendsto ν atTop (𝓝 μ) := by
  have H := isTightMeasureSet_of_tendsto_charFun (μ := fun j => (ν j : Measure _)) hc h
  have hk : IsCompact (closure (range ν)) := by
    apply isCompact_closure_of_isTightMeasureSet
    simpa [Set.range] using H
  obtain ⟨μ,_,σ,hs,hh⟩ := hk.tendsto_subseq (x := ν) (fun j => subset_closure (mem_range_self j))
  have he : charFun μ = f := by
    funext v
    exact tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hh v)
      ((h v).comp hs.tendsto_atTop)
  exact ⟨μ,he,ProbabilityMeasure.tendsto_of_tendsto_charFun (by rw [he];exact h)⟩

def ballLaw (p : Winding.Transform P X Z F) (hy : inside y) (ε : ℝ) (hε : 0 < ε) :
    ProbabilityMeasure (State n) := by
  have he : P (Winding.neighborhood X y ε) ≠ 0 :=
    (ENNReal.toReal_pos_iff.mp (p.support y hy ε hε)).1.ne'
  have := cond_isProbabilityMeasure he
  exact ⟨(ProbabilityTheory.cond P (Winding.neighborhood X y ε)).map Z,
    (Measure.isProbabilityMeasure_map_iff p.angle.aemeasurable).mpr inferInstance⟩

theorem ball_char (p : Winding.Transform P X Z F) (hy : inside y) (ε : ℝ) (hε : 0 < ε)
    (v : State n) :
    charFun (ballLaw p hy ε hε) v = Winding.average P X Z ε v y := by
  rw [charFun_apply]
  unfold ballLaw
  simp only [ProbabilityMeasure.coe_mk]
  rw [integral_map p.angle.aemeasurable (by fun_prop),ProbabilityTheory.cond,integral_smul_measure,
    ENNReal.toReal_inv,Complex.real_smul,Complex.ofReal_inv,Winding.average,div_eq_inv_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with ω
  simp [phase,PiLp.inner_apply,mul_comm]

theorem endpoint_probability (p : Winding.Transform P X Z F) (hy : inside y)
    (hc : ContinuousAt (fun v => F v y) 0) :
    ∃ μ : ProbabilityMeasure (State n), (∀ v, charFun μ v = F v y) ∧
      ∀ ε : ℕ → ℝ, ∀ hε : ∀ j, 0 < ε j, Tendsto ε atTop (𝓝 0) →
        Tendsto (fun j => ballLaw p hy (ε j) (hε j)) atTop (𝓝 μ) := by
  have H (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (he : Tendsto ε atTop (𝓝 0)) (v : State n) :
      Tendsto (fun j => charFun (ballLaw p hy (ε j) (hε j)) v) atTop (𝓝 (F v y)) := by
    simp_rw [ball_char]
    exact (p.limit v hy).comp (tendsto_nhdsWithin_iff.mpr ⟨he,.of_forall hε⟩)
  obtain ⟨δ,_,hd,hl⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨μ,hμ,_⟩ := levy hc (H δ hd hl)
  refine ⟨μ,congrFun hμ,fun ε hε he => ProbabilityMeasure.tendsto_of_tendsto_charFun ?_⟩
  rw [hμ]
  exact H ε hε he

end FlagAreas.Bridge
