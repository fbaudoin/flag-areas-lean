module

public import FlagAreas.Pinned.Sheets

/-! Disintegration of the path law at a wrapped endpoint. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Pinned

open FlagAreas.Period ProbabilityTheory

variable {n : ℕ} {x y v : Coord n} {b t ε : ℝ}

variable {μ : Measure (Coord n)} {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] {P : Measure Ω} [IsProbabilityMeasure P] {L : Ω → Lift n}

def sector (L : Ω → Lift n) (k : WindingIndex n) := {ω | (L ω).2 ∈ cell k}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sector_meas (hm : Measurable L) (k : WindingIndex n) :
    MeasurableSet (sector L k) := hm.snd (cell_meas k)

def half (P : Measure Ω) [IsProbabilityMeasure P] (L : Ω → Lift n) :=
  condDistrib id (project ∘ L) P

instance (P : Measure Ω) [IsProbabilityMeasure P] (L : Ω → Lift n) :
    IsMarkovKernel (half P L) := by unfold half;infer_instance

theorem conditional_sheet (ref : Reference μ) (hn : 2 ≤ n) (hb : b ≠ 0)
    (ht : 0 < t) (hx : inside x) (hm : Measurable L)
    (hl : P.map L = ((law 0 μ).prod volume).withDensity (density b t x)) :
    ∀ᵐ p ∂base μ, ∀ k, heat b t x p * half P L p (sector L k) = sheet b t x k p := by
  have hn' : 0 < n := by omega
  have := ref.probability 0 hn'
  have : IsFiniteMeasure (base μ) := by unfold base;infer_instance
  have hM := (project_meas n).comp hm
  have hD := project_law ref hn hb ht hx hm hl
  refine ae_all_iff.mpr fun k => ?_
  have hK := Kernel.measurable_coe (half P L) (sector_meas hm k)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite ((heat_meas hn' b t x).mul hK)
    (sheet_meas hn' b t x k) fun s hs _ => ?_
  erw [← setLIntegral_withDensity_eq_setLIntegral_mul _ (heat_meas hn' b t x) hK hs,
    ← hD,Measure.restrict_map hM hs,lintegral_map hK hM,← withDensity_apply _ hs,
    ← sheet_law ref hn' hm hl k,Measure.map_apply hM hs,Measure.restrict_apply (hM hs)]
  exact setLIntegral_preimage_condDistrib hM measurable_id.aemeasurable (sector_meas hm k) hs

theorem half_endpoint (P : Measure Ω) [IsProbabilityMeasure P] (hm : Measurable L) :
    ∀ᵐ p ∂P.map (project ∘ L), ∀ᵐ ω ∂half P L p, project (L ω) = p := by
  have hM := (project_meas n).comp hm
  have hs : MeasurableSet {z : Point n × Ω | project (L z.2) = z.1} :=
    measurableSet_eq_fun (hM.comp measurable_snd) measurable_fst
  rw [← Measure.ae_compProd_iff (p := fun z => project (L z.2) = z.1) hs,
    half,compProd_map_condDistrib hM.aemeasurable measurable_id.aemeasurable]
  exact (ae_map_iff (hM.prodMk measurable_id).aemeasurable hs).mpr (.of_forall fun _ => rfl)

end FlagAreas.Pinned
