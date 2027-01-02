module

public import FlagAreas.Transport.Factor
public import FlagAreas.Strong.Increments

/-! Independence of the initial frame and relative future. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Transport

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

open FlagAreas.Normal
variable {B : Driver.Noise n Ω}

open ProbabilityTheory
open Strong (relative future)
open Symmetry (flagPath flagPath_meas)
open FlagAreas.Bundle (signal signal_meas Signals)

theorem associate {E F G : Type*} [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G]
    {u : Ω → E} {v : Ω → F} {w : Ω → G}
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (h : IndepFun u (fun x => (v x,w x)) P) (k : IndepFun v w P) :
    IndepFun (fun x => (u x,v x)) w P := by
  have e : IndepFun u v P := h.comp measurable_id measurable_fst
  have a := hu.aemeasurable (μ := P)
  have b := hv.aemeasurable (μ := P)
  have c := hw.aemeasurable (μ := P)
  rw [indepFun_iff_map_prod_eq_prod_map_map (hu.prodMk hv).aemeasurable c,
    e.map_prod_eq_prod_map_map a b]
  rw [← MeasurableEquiv.prodAssoc.map_measurableEquiv_injective.eq_iff,
    Measure.prodAssoc_prod,Measure.map_map MeasurableEquiv.prodAssoc.measurable
      ((hu.prodMk hv).prodMk hw),← k.map_prod_eq_prod_map_map b c]
  exact h.map_prod_eq_prod_map_map a (hv.prodMk hw).aemeasurable

variable [NeZero n]

theorem initial {E : Type*} [MeasurableSpace E] {W : Ω → E} (hw : Measurable[ℱ 0] W)
    (b : Driver.Solution P ℱ U B 1 n) :
    IndepFun W (Strong.joint (relative U 0) (future 0 B)) P := by
  have q := Strong.relative_solution b direction_skew (Driver.full_diagonal n)
    (Driver.full_correction n) 0
  have hm : Measurable (Strong.joint (relative U 0) (future 0 B)) :=
    (Measurable.of_eval fun t : ℝ≥0 => Normal.observed q.continuous t.val_nonneg).prodMk
      (Measurable.of_eval fun t : ℝ≥0 => Strong.read q.drivers t.val_nonneg)
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A C ha hc
  have he := congrArg (fun μ : Measure (Strong.Trajectory n) => μ C)
    (Strong.increments b direction_skew (Driver.full_diagonal n) (Driver.full_correction n)
      0 (hw ha))
  simp only [Measure.map_apply hm hc,Measure.restrict_apply (hm hc),
    smul_apply,smul_eq_mul] at he
  rw [inter_comm]
  exact he


theorem projected_independent (hn : 2 ≤ n) (b : Driver.Solution P ℱ U B 1 n) :
    IndepFun (fun x => (U 0 x,flagPath U x)) (signal B) P := by
  have q := Strong.relative_solution b direction_skew (Driver.full_diagonal n)
    (Driver.full_correction n) 0
  have e := (Strong.converse direction_skew (Driver.full_diagonal n)
    (Driver.full_correction n) q.continuous q.drivers q.equation).1
  have k := Bundle.independence hn e q
  let f (z : Strong.Trajectory n) :=
    ((fun t => flag (z.1 t)),fun (t : ℝ≥0) j => z.2 t (j,j))
  have hf : Measurable f :=
    (Measurable.of_eval fun t => (flag_measurable n).comp
      ((measurable_pi_apply t).comp measurable_fst)).prodMk
      (Measurable.of_eval fun t => Measurable.of_eval fun j =>
        (measurable_pi_apply (j,j)).comp ((measurable_pi_apply t).comp measurable_snd))
  have hi := (initial (Strong.start_meas b.continuous) b).comp measurable_id hf
  have H := associate (Normal.observed b.continuous le_rfl) (flagPath_meas q.continuous)
    (signal_meas q.recover) hi k
  let g (z : Frame n × (ℝ≥0 → FullFlag n)) := (z.1,fun t => act z.1 (z.2 t))
  have hg : Measurable g := by
    refine measurable_fst.prodMk (Measurable.of_eval fun t => ?_)
    have hm : Measurable (fun z : Frame n × (ℝ≥0 → FullFlag n) => (z.1,z.2 t)) :=
      measurable_fst.prodMk ((measurable_pi_apply t).comp measurable_snd)
    simpa only [Function.comp_def,Function.uncurry] using (Normal.joint n).measurable.comp hm
  refine (H.comp hg measurable_id).congr (.of_forall fun x => ?_) ?_
  · refine Prod.ext rfl (funext fun t => ?_)
    change act (U 0 x) (flag (relative U 0 t x)) = flag (U t x)
    simp [act_flag,relative]
  filter_upwards [b.drivers.paths] with x hx
  funext t j
  simp [signal,future,(hx j j).1]

end FlagAreas.Transport
