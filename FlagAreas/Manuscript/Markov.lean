module

public import FlagAreas.Manuscript.Step

/-! Markov property for masses and areas in §4.2. First sample the final
masses from the Jacobi kernel at twice the elapsed time. Then sample the
area increment from the §4.3 law for this pair of masses. -/

open Filter Topology MeasureTheory Set ProbabilityTheory FlagAreas.Geometry FlagAreas.Area
open FlagAreas.Dirichlet FlagAreas.Endpoint FlagAreas.JacobiProcess
open scoped NNReal Matrix.Norms.Operator FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Manuscript

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin (n+1)}
    {X : ℝ → Ω → FullFlag (n+1)} {A : ℝ → Ω → State (n+1)} {t : ℝ}

abbrev PolarState (n : ℕ) := Point n × State (n+1)

def polarPath (r : Fin (n+1)) (X : ℝ → Ω → FullFlag (n+1)) (A : ℝ → Ω → State (n+1))
    (s : ℝ) (ω : Ω) : PolarState n := (massPoint r (X s ω),A s ω)

def radialKernel (n : ℕ) (t : ℝ) : Kernel (Point n) (Point n) :=
  JacobiProcess.kernel (shapes 0) (massPoint (Fin.last n) (flag 1)) (2*t)

instance radialKernel_markov (n : ℕ) (t : ℝ) : IsMarkovKernel (radialKernel n t) := by
  unfold radialKernel
  infer_instance

def massStep (n : ℕ) (t : ℝ) : Kernel (PolarState n) (Point n) :=
  (radialKernel n t).comap Prod.fst measurable_fst

instance massStep_markov (n : ℕ) (t : ℝ) : IsMarkovKernel (massStep n t) := by
  unfold massStep
  infer_instance

def angleStep (hn : 0 < n) (ht : 0 < t) : Kernel (PolarState n × Point n) (State (n+1)) :=
  (pairKernel hn ht).comap (fun q => (q.1.1.val,q.2.val)) (by fun_prop)

instance angleStep_markov (hn : 0 < n) (ht : 0 < t) : IsMarkovKernel (angleStep hn ht) := by
  unfold angleStep
  infer_instance

def advance (q : PolarState n × Point n × State (n+1)) : PolarState n :=
  (q.2.1,q.1.2 + q.2.2)

theorem advance_meas (n : ℕ) : Measurable (advance (n := n)) := by unfold advance;fun_prop

def polarTransition (hn : 0 < n) (ht : 0 < t) : Kernel (PolarState n) (PolarState n) :=
  update ((massStep n t).compProd (angleStep hn ht)) advance (advance_meas n)

instance polarTransition_markov (hn : 0 < n) (ht : 0 < t) :
    IsMarkovKernel (polarTransition hn ht) := by
  unfold polarTransition
  infer_instance

theorem WithArea.radial_step (h : WithArea P ℱ r X A) (s : ℝ≥0) (ht : 0 < t) :
    Step P (ℱ s) (polarPath r X A s) (fun ω => massPoint r (X (s+t) ω)) (massStep n t) := by
  have p := flag_radial h.diffusion r
  intro B hb D hd
  have e := p.markov (massPoint (Fin.last n) (flag 1)) (le_add_of_nonneg_right ht.le) hb
  rw [add_sub_cancel_left,Measure.snd_compProd] at e
  have hm := p.meas (add_nonneg s.coe_nonneg ht.le)
  have E := congrArg (fun μ : Measure (Point n) => μ D) e
  simp only [Measure.map_apply hm hd,Measure.restrict_apply (hm hd),
    Measure.bind_apply hd (Kernel.measurable _).aemeasurable,
    lintegral_map (Kernel.measurable_coe _ hd) (p.meas s.coe_nonneg)] at E
  rw [inter_comm]
  exact E

theorem WithArea.markov (h : WithArea P ℱ r X A) (hn : 0 < n) (s : ℝ≥0) (ht : 0 < t)
    {B : Set Ω} (hb : MeasurableSet[ℱ s] B) :
    let Z := polarPath r X A
    (P.restrict B).map (Z (s+t)) =
      ((P.restrict B).map (Z s)).bind (polarTransition hn ht) := by
  intro Z
  let Y := fun v ω => massPoint r (X v ω)
  have he : ℱ s ≤ pastEndpoint ℱ (flagWeights X r) s t := le_sup_left
  have hz : Measurable[ℱ s] (Z s) :=
    ((flag_radial h.diffusion r).adapted s).prodMk (h.adapted s)
  have hy : Measurable[pastEndpoint ℱ (flagWeights X r) s t] (Y (s+t)) := by
    apply Measurable.subtype_mk
    exact (show Measurable[given (flagWeights X r (s+t))] (flagWeights X r (s+t)) from
      Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl
  have hw : Measurable (TwoPoint.change s A t) :=
    (h.meas ⟨s+t,add_nonneg s.coe_nonneg ht.le⟩).sub (h.meas s)
  have g : Step P (pastEndpoint ℱ (flagWeights X r) s t) (fun ω => (Z s ω,Y (s+t) ω)) (TwoPoint.change s A t) (angleStep hn ht) :=
    step_of_condDistrib (h.past_le s ht) hw (h.past_law hn s ht)
  have H := (h.radial_step s ht).compose g he (h.past_le s ht) hz hy hw hb
  have D := congrArg (Measure.map advance) H
  rw [Measure.map_map (advance_meas n)
    ((hz.mono (ℱ.le s) le_rfl).prodMk ((hy.mono (h.past_le s ht) le_rfl).prodMk hw)),
    map_compProd _ _ _ (advance_meas n)] at D
  have e : (advance ∘ fun ω => (Z s ω,Y (s+t) ω,TwoPoint.change s A t ω)) = Z (s+t) := by
    funext ω
    simp [advance,TwoPoint.change,Z,Y,polarPath]
  rw [e] at D
  exact D

end FlagAreas.Manuscript
