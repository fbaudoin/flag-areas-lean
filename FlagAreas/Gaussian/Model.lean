module

public import FlagAreas.Gaussian.Basis
public import FlagAreas.Gaussian.Discount

/-! Two families of tests on the same matrix diffusion. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching FlagAreas.Geometry FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n} {Z : ℝ → Ω → ℂ}
    {D : Directions n} {B : Cov n} {r : Fin n} {V : Frame n} {U : ℝ → Ω → Frame n}
    {u : Coord n} {b : ℝ} {k : Index n}

def phase (u : Coord n) (A : ℝ → Ω → State n) (t : ℝ) (x : Ω) :=
  mode u 1 (A t x)

def cost (B : Cov n) (u : Coord n) (Y : ℝ → Ω → Coord n) (t : ℝ) (x : Ω) :=
  potential B u (Y t x)

theorem masses_obs (p : ContinuousFrame P ℱ U) (r : Fin n) :
    Observed ℱ (massPath (rowPath U r)) := by
  intro t ht
  rw [Real.toNNReal_of_nonneg ht]
  have he := p.entry ⟨t,ht⟩ r
  let _ := ℱ ⟨t,ht⟩
  apply Measurable.of_eval
  intro j
  exact (he j).norm.pow_const _

theorem phase_paths (u : Coord n) (p : ContinuousFrame P ℱ U)
    (h : InteriorPaths P (massPath (rowPath U r)) (wind (rowPath U r))) :
    Paths P ℱ (massPath (rowPath U r)) (phase u (wind (rowPath U r))) := by
  refine ⟨masses_obs p r,?_,?_⟩
  · intro t ht
    rw [Real.toNNReal_of_nonneg ht]
    have H : Measurable (fun a : State n => mode u 1 a) := by unfold mode; fun_prop
    exact H.comp (wind_adapted (Z := rowPath U r) (ℱ := ℱ)
      (fun s j => p.entry s r j) ⟨t,ht⟩)
  · filter_upwards [h.paths] with ω hx
    have H : Continuous (fun a : State n => mode u 1 a) := by unfold mode; fun_prop
    exact ⟨continuousOn_pi.mpr hx.1,H.comp_continuousOn hx.2.1,fun t ht =>
      ⟨mode_norm_le u 1 _ (by simp),hx.2.2 t ht⟩⟩

omit m in
theorem phase_eq (u : Coord n) (k : Index n) (t : ℝ) (x : Ω) :
    basis u Y (phase u A) k t x = mixed u k (Y t x) (A t x) := by
  have H : mode u 1 0 = 1 := by simp [mode]
  rw [basis,phase,mixed,H,mul_one,mul_comm,mixed]

variable [IsProbabilityMeasure P]

/-- The row tests can come from constant matrix directions or from
directions depending on the current frame. -/
structure ChartModel (P : Measure Ω) (ℱ : Filtration ℝ≥0 m)
    (U : ℝ → Ω → Frame n) (r : Fin n) (B : Cov n) (a : Coord n) : Prop where
  cont : ContinuousFrame P ℱ U
  interior : InteriorPaths P (massPath (rowPath U r)) (wind (rowPath U r))
  nonexit : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → InChart (U t x) r
  data : ∀ X : Frame n, ∃ D, matrixData D (X r) = rowModel B (X r)
  paths : ∀ᵐ x ∂P, ContinuousOn (fun t => logState a (rowPath U r) t x) (Ici 0)
  chart : ∀ {f : Test n}, SmoothTest f → ∀ L,
    ChartTest P ℱ (logState a (rowPath U r))
      (fun t ω => f (weights (U t ω) r) (wind (rowPath U r) t ω))
      (fun t ω => angularGenerator B f (weights (U t ω) r) (wind (rowPath U r) t ω)) L

theorem matrix_model (hp : MatrixProblem D P ℱ U)
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r))
    (hn : 2 ≤ n) (hv : InChart V r) (p : ContinuousFrame P ℱ U)
    (init : ∀ᵐ ω ∂P, U 0 ω = V) :
    ChartModel P ℱ U r B (initialAngles V r) := by
  have H := hp.log_paths h hn hv p init
  exact ⟨p,hp.interior h hn hv p init,hp.nonexit h hn hv p.paths init,fun X => ⟨D,h X⟩,
    H.mono fun _ hx => hx.1,fun hf L => hp.chart h p _ (H.mono fun _ hx => hx.2) hf L⟩

variable {a : Coord n}

theorem phase_tests (hp : ChartModel P ℱ U r B a) (u : Coord n) :
    Tests P ℱ (massPath (rowPath U r)) (phase u (wind (rowPath U r))) u
      (rate u + quadratic B u) := by
  have i := hp.interior
  have p := hp.cont
  have q := phase_paths u p i
  refine ⟨q,fun k => local_chart_test (q.bounded u _ k) (p.observed r a)
    univ (fun L _ => ?_) (hp.paths.mono fun _ hx => ⟨hx,fun _ _ => mem_univ _⟩)
    (q.basis_obs _ _) (q.action_obs _ _ _)⟩
  apply local_congr (hp.chart (mixed_smooth u k) L).localChart
  filter_upwards [i.paths] with x hx t ht
  refine ⟨phase_eq _ _ _ _,?_⟩
  simp only [action,rhs,phase_eq]
  exact (angular_mixed u k _ B (fun j => (hx.2.2 t ht j).1)).symm


omit [IsProbabilityMeasure P] in
theorem cost_cont (i : InteriorPaths P Y A) (B : Cov n) (u : Coord n) :
    ∀ᵐ x ∂P, ContinuousOn (fun t => cost B u Y t x) (Ici 0) := by
  filter_upwards [i.paths] with x hx
  have H : ContinuousOn (fun t => Y t x) (Ici 0) := continuousOn_pi.mpr hx.1
  intro t ht
  exact (potential_cont B u (fun j => (hx.2.2 t ht j).1)).comp_continuousWithinAt
    (f := fun t => Y t x) (H t ht)

theorem discount_tests (hp : ChartModel P ℱ U r B a) (u : Coord n) :
    Tests P ℱ (massPath (rowPath U r)) (discount (cost B u (massPath (rowPath U r)))) u
      (rate u + quadratic B u) := by
  let Y := massPath (rowPath U r)
  have i := hp.interior
  have p := hp.cont
  have obs : Observed ℱ (cost B u Y) :=
    fun t ht => (potential_meas B u).comp (masses_obs p r t ht)
  have w : Weight P ℱ (discount (cost B u Y)) (speed (cost B u Y)) := by
    apply discount_weight obs
    filter_upwards [cost_cont i B u,hp.nonexit] with x hx he
    refine ⟨hx,fun t ht => ?_⟩
    obtain ⟨_,h⟩ := hp.data (U t x)
    exact potential_nonneg h (he t ht) u
  have q : Paths P ℱ Y (discount (cost B u Y)) := by
    refine ⟨masses_obs p r,w.obs,?_⟩
    filter_upwards [i.paths,w.paths] with ω hx hw
    exact ⟨continuousOn_pi.mpr hx.1,hw.1,fun t ht => ⟨hw.2.2.2.1 t ht,hx.2.2 t ht⟩⟩
  refine ⟨q,fun k => local_chart_test (q.bounded u _ k) (p.observed r a)
    univ (fun L _ => ?_) (hp.paths.mono fun _ hx => ⟨hx,fun _ _ => mem_univ _⟩)
    (q.basis_obs _ _) (q.action_obs _ _ _)⟩
  apply local_congr (w.chart (hp.chart (radial_smooth u k) L))
  filter_upwards [i.paths] with x hx t ht
  refine ⟨rfl,?_⟩
  rw [action_eq B u k (fun j => (hx.2.2 t ht j).1),
    ← cancellation B u k _ (wind (rowPath U r) t x)]
  change discount (cost B u Y) t x * (angularGenerator B (radial u k) (Y t x) _ -
    ↑(cost B u Y t x) * mixed u k (Y t x) 0) =
    -↑(cost B u Y t x) * discount (cost B u Y) t x * mixed u k (Y t x) 0 +
      discount (cost B u Y) t x * angularGenerator B (radial u k) (Y t x) _
  ring

end FlagAreas.Gaussian
