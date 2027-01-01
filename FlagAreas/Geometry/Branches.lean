module

public import FlagAreas.Geometry.SmoothMatrix

/-! Local extension of a lifted observation to a global smooth matrix test. -/

open Filter Topology MeasureTheory Set Matrix Complex
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ}

theorem extend_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] {f : E → ℂ} {x : E} (h : ContDiffAt ℝ 2 f x) :
    ∃ F : E → ℂ, ContDiff ℝ 2 F ∧ F =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (h.eventually (by norm_num))
  let b : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun y => (b y : ℂ) * f y, contDiff_iff_contDiffAt.mpr fun y => ?_, ?_⟩
  · by_cases hy : y ∈ tsupport b
    · rw [b.tsupport_eq] at hy
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y b.contDiffAt).mul (hball hy)
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [hz]
  · filter_upwards [b.eventuallyEq_one] with y hy
    simp [hy]

def rowExp (L : Row n) : Row n := fun j => cexp (L j)

def angles (a : Coord n) (L : Row n) : Coord n := fun j => (L j).im - a j

def branch (a : Coord n) (L z : Row n) : Coord n :=
  fun j => localPhase (angles a L j) (cexp (L j)) (z j)

theorem rowExp_continuous : Continuous (rowExp (n := n)) :=
  continuous_pi fun j => Complex.continuous_exp.comp (continuous_apply j)

theorem branch_local (a : Coord n) (L : Row n) :
    ∀ᶠ K in 𝓝 L, branch a L (rowExp K) = angles a K := by
  have H (j : Fin n) : ∀ᶠ K : Row n in 𝓝 L, (K j - L j).im ∈ Ioo (-Real.pi) Real.pi :=
    by
      have hc : Continuous (fun K : Row n => (K j - L j).im) := by fun_prop
      exact hc.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simp [Real.pi_pos]))
  filter_upwards [eventually_all.mpr H] with K hK
  funext j
  rw [branch, localPhase, rowExp, ← Complex.exp_sub, Complex.log_exp (hK j).1 (hK j).2.le,
    sub_im, angles, angles]
  ring

theorem branch_smooth (a : Coord n) (L : Row n) :
    ContDiffAt ℝ 2 (branch a L) (rowExp L) := by
  apply contDiffAt_pi.mpr
  intro j
  have he : ContDiffAt ℝ 2 (fun z : Row n => z j / cexp (L j)) (rowExp L) := by fun_prop
  have h : rowExp L j / cexp (L j) ∈ slitPlane := by
    rw [rowExp, div_self (exp_ne_zero _)]
    exact one_mem_slitPlane
  exact contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp (rowExp L)
    (((Complex.contDiffAt_log h).restrict_scalars ℝ).comp
      (g := Complex.log) (f := fun z : Row n => z j / cexp (L j)) (rowExp L) he))

theorem masses_smooth : ContDiff ℝ 2 (masses (n := n)) := by
  apply contDiff_pi.mpr
  intro j
  simp only [masses, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h : ContDiff ℝ 2 (fun z : Row n => z j) := by fun_prop
  have hr := Complex.reCLM.contDiff.comp h
  have hi := Complex.imCLM.contDiff.comp h
  exact (hr.mul hr).add (hi.mul hi)

def SmoothTest (f : Test n) : Prop :=
  ∀ p : Coord n × Coord n, (∀ j, 0 < p.1 j) → ContDiffAt ℝ 2 (Function.uncurry f) p

theorem local_extension (a : Coord n) (L : Row n) {f : Test n} (hf : SmoothTest f) :
    ∃ F : Row n → ℂ, ContDiff ℝ 2 F ∧
      ∀ᶠ K in 𝓝 L, F (rowExp K) = f (masses (rowExp K)) (angles a K) := by
  have hp (j : Fin n) : 0 < masses (rowExp L) j :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (exp_ne_zero _))
  have hs : ContDiffAt ℝ 2 (fun z => f (masses z) (branch a L z)) (rowExp L) :=
    (hf (masses (rowExp L), branch a L (rowExp L)) hp).comp
      (g := Function.uncurry f) (f := fun z => (masses z, branch a L z)) (rowExp L)
      (masses_smooth.contDiffAt.prodMk (branch_smooth a L))
  obtain ⟨F, hF, he⟩ := extend_test hs
  refine ⟨F, hF, ?_⟩
  filter_upwards [rowExp_continuous.continuousAt.eventually he, branch_local a L] with K h h'
  exact h.trans (by rw [h'])


def logCurve (L : Row n) (U : Frame n) (r : Fin n) (H : Mat n) (t : ℝ) : Row n :=
  fun j => L j + Complex.log (flow U H t r j / U r j)

theorem logCurve_tendsto (L : Row n) (U : Frame n) (r : Fin n) (H : Mat n)
    (hu : InChart U r) : Tendsto (logCurve L U r H) (𝓝 0) (𝓝 L) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have ht := ((entry_flow U H r j).velocity.continuousAt.div_const (U r j))
  have h : flow U H 0 r j / U r j ∈ slitPlane := by
    rw [flow_zero, div_self (hu j)]; exact one_mem_slitPlane
  have h1 := (Complex.hasDerivAt_log h).continuousAt.comp
    (f := fun t => flow U H t r j / U r j) ht
  have h2 := (h1.const_add (L j)).tendsto
  simpa only [flow_zero, div_self (hu j), Complex.log_one, add_zero, Function.comp_def,
    logCurve] using h2

theorem logCurve_exp {L : Row n} (U : Frame n) (r : Fin n) (H : Mat n)
    (hL : rowExp L = U r) :
    ∀ᶠ t in 𝓝 0, rowExp (logCurve L U r H t) = flow U H t r := by
  have hu (j : Fin n) : U r j ≠ 0 := by rw [← hL]; exact exp_ne_zero _
  have hn (j : Fin n) : ∀ᶠ t in 𝓝 0, flow U H t r j ≠ 0 :=
    (entry_flow U H r j).velocity.continuousAt.eventually_ne (by rw [flow_zero]; exact hu j)
  filter_upwards [eventually_all.mpr hn] with t ht
  funext j
  rw [rowExp, logCurve, Complex.exp_add, Complex.exp_log (div_ne_zero (ht j) (hu j)),
    show cexp (L j) = U r j from congrFun hL j, mul_div_cancel₀ _ (hu j)]

theorem logCurve_angles (L : Row n) (U : Frame n) (r : Fin n) (H : Mat n)
    (a : Coord n) (t : ℝ) :
    angles a (logCurve L U r H t) = movingPhase U r (angles a L) H t := by
  funext j
  simp only [angles, logCurve, add_im, movingPhase, localPhase]
  ring

theorem row_smooth (r : Fin n) : ContDiff ℝ 2 (fun M : Mat n => M r) :=
  contDiff_pi.mpr fun j => (Matrix.entryLinearMap ℝ ℂ r j).toContinuousLinearMap.contDiff

theorem local_operator {L : Row n} {a : Coord n} {F : Row n → ℂ} {f : Test n}
    (hF : ∀ᶠ K in 𝓝 L, F (rowExp K) = f (masses (rowExp K)) (angles a K))
    (D : Directions n) (U : Frame n) (r : Fin n) (hL : rowExp L = U r) :
    matrixOperator D (fun M => F (M r)) U = squares D U r (angles a L) f := by
  have hu : InChart U r := fun j => by rw [← hL]; exact exp_ne_zero _
  unfold matrixOperator squares
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let H := D i j
  have he : (fun t => F (flow U H t r)) =ᶠ[𝓝 0] fun t =>
      f (movingMass U r H t) (movingPhase U r (angles a L) H t) := by
    filter_upwards [(logCurve_tendsto L U r H hu).eventually hF,
      logCurve_exp U r H hL] with t ht he
    rw [he, logCurve_angles] at ht
    exact ht
  exact he.deriv.deriv_eq

end FlagAreas.Geometry
