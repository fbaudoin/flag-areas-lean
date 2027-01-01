module

public import FlagAreas.Doob.Transition
public import FlagAreas.Berger.RotationLaw

/-! Propagating the sphere moments from a random initial position. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Doob

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

def stepKernel (hn : 2 ≤ n) (b t : ℝ) : Kernel (Row n) (Row n) :=
  ⟨transition b t,transition_meas (by omega) b t⟩

theorem markov (hn : 2 ≤ n) (hb : b ≠ 0) (t : ℝ) :
    IsMarkovKernel (stepKernel hn b t) := ⟨probability hn hb t⟩

open Classical in
def mean (L : Form n) (b s : ℝ) (z : Row n) (i j : ℕ) (t : ℝ) : ℂ :=
  if z ∈ regularSphere n then ∫ w, test L i j w ∂transition b (t-s) z else 0

theorem evolves (hn : 2 ≤ n) (hb : b ≠ 0) (L : Form n) (s : ℝ) (z : Row n) :
    Evolution L b s (mean L b s z) := by
  by_cases hz : z ∈ regularSphere n
  case neg =>
    have H : Evolution L b s (fun _ _ _ => 0) :=
      ⟨fun _ _ => continuousOn_const,fun _ _ t _ => by simpa using hasDerivAt_const t (0 : ℂ)⟩
    exact H.transfer fun _ _ _ _ => by simp [mean,hz]
  obtain ⟨Q,hQ⟩ := source_exists hn hb hz.2 (nonzero hz)
  obtain ⟨P,ℱ,Z,G,p,hm,he,hg⟩ := hQ.diffusion
  have E := p.evolution le_rfl MeasurableSet.univ L
  let M := Berger.moment (P : Measure _) Z univ L
  have D : Evolution L b s (fun i j t => M i j (t-s)) := by
    refine ⟨fun i j => (E.cont i j).comp (continuous_id.sub continuous_const).continuousOn
      (fun t ht => sub_nonneg.mpr ht),?_⟩
    intro i j t ht
    simpa [Function.comp_def,M] using (E.deriv i j (t-s) (sub_pos.mpr ht)).scomp t
      ((hasDerivAt_id' t).sub_const s)
  apply D.transfer
  intro i j t ht
  have hu := sub_nonneg.mpr ht
  rw [mean,ite_eq_left hz,← law hn hb hu hz hQ,← he,Measure.map_map (pos_meas _) hm,
    integral_map ((pos_meas _).comp hm).aemeasurable
      (test_smooth L i j).continuous.measurable.aestronglyMeasurable]
  simp only [M,Berger.moment,Measure.restrict_univ]
  exact integral_congr_ae (hg.mono fun ω h => congrArg (test L i j)
    (congrArg Prod.fst (h.2 _ hu)))

theorem average (hn : 2 ≤ n) (hb : b ≠ 0) (L : Form n) (s : ℝ)
    (μ : Measure (Row n)) [IsFiniteMeasure μ] :
    Evolution L b s (fun i j t => ∫ z, mean L b s z i j t ∂μ) := by
  apply Evolution.average (evolves hn hb L s)
  · intro i j t _
    have := markov hn hb (t-s)
    exact Measurable.ite regular_meas
      ((test_smooth L i j).continuous.stronglyMeasurable.integral_kernel
        (κ := stepKernel hn b (t-s))).measurable measurable_const
  intro i j
  obtain ⟨C,hC⟩ := sphere_compact.exists_bound_of_continuousOn
    (test_smooth L i j).continuous.continuousOn
  refine ⟨max C 0,fun z t ht => ?_⟩
  unfold mean
  split
  next hz =>
    have := probability hn hb (t-s) z
    apply le_trans _ (le_max_left _ _)
    exact norm_integral_le_of_norm_le_const
      ((support hn hb (sub_nonneg.mpr ht) hz).mono fun w hw => hC w hw.2) |>.trans
        (by simp)
  next => simp

end FlagAreas.Doob
