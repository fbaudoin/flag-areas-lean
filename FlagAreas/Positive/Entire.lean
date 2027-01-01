module

public import FlagAreas.Positive.Decay

/-! The inverse Fourier transform is entire along each real direction. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet
open FlagAreas.Bridge
open scoped RealInnerProductSpace

@[expose] public noncomputable section

namespace FlagAreas.Positive

variable {n : ℕ} {u x y : Coord n} {r b t s : ℝ}

theorem term_cont (hn : 2 ≤ n) (hx : inside x) (hy : inside y) (ht : 0 < t)
    (b : ℝ) (v : State n) (z : ℂ) : Continuous (term b t x y v z) := by
  refine Continuous.mul ?_ ((phi_cont hn hx hy ht b).comp ?_)
  · unfold slope
    fun_prop
  · unfold Inversion.scale
    fun_prop

theorem term_deriv (b t : ℝ) (x y : Coord n) (v u : State n) (z : ℂ) :
    HasDerivAt (fun w => term b t x y v w u) (slope v u * term b t x y v z u) z := by
  simpa only [term,one_mul,mul_assoc,mul_left_comm,mul_comm] using
    ((((hasDerivAt_id' z).mul_const (slope v u)).cexp).mul_const (phi b t x y (Inversion.scale u)))

def line (b t : ℝ) (x y : Coord n) (v : State n) (z : ℂ) :=
  ∫ u, term b t x y v z u

theorem entire (hn : 2 ≤ n) (hx : inside x) (hy : inside y) (ht : 0 < t)
    (hb : b ≠ 0) (v : State n) : Differentiable ℂ (line b t x y v) := by
  intro z
  let R := ‖z‖+1
  let G (w : ℂ) (u : State n) := slope v u * term b t x y v w u
  have hc := term_cont hn hx hy ht b v
  have hG : Continuous (G z) := by
    exact Continuous.mul (by unfold slope;fun_prop) (hc z)
  have hi := majorant_int (n := n) (decay_pos ht hb) (growth v R)
  have hI : Integrable (term b t x y v z) := by
    apply hi.mono' (hc z).aestronglyMeasurable
    refine .of_forall fun u => le_trans ?_
      (dominate hn hx hy ht hb v u (z := z) (show ‖z‖ ≤ R by unfold R;linarith))
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (norm_nonneg _))
  have hs : {w : ℂ | ‖w‖ ≤ R} ∈ 𝓝 z :=
    continuous_norm.continuousAt.eventually (eventually_le_nhds (show ‖z‖ < R by unfold R;linarith))
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := term b t x y v) (F' := G) (bound := majorant (growth v R) (decay b t))
    hs (.of_forall fun w => (hc w).aestronglyMeasurable) hI hG.aestronglyMeasurable
    (.of_forall fun u w hw => (norm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_right (show ‖slope v u‖ ≤ Real.exp ‖slope v u‖ by linarith [Real.add_one_le_exp ‖slope v u‖]) (norm_nonneg _)).trans
        (dominate hn hx hy ht hb v u hw))) hi
    (.of_forall fun u w _ => term_deriv b t x y v u w)
  exact H.2.differentiableAt


theorem line_eq (b t : ℝ) (x y : Coord n) (v : State n) (a : ℝ) :
    (line b t x y v a).re = pdf b t x y (a • v) := by
  unfold line Bridge.pdf Inversion.inverse
  congr 2
  funext u
  unfold term Inversion.wave slope
  rw [real_inner_smul_left,Complex.ofReal_mul]
  ring_nf

theorem analytic (hn : 2 ≤ n) (hx : inside x) (hy : inside y) (ht : 0 < t)
    (hb : b ≠ 0) (v : State n) :
    AnalyticOnNhd ℝ (fun a : ℝ => pdf b t x y (a • v)) univ := by
  simp_rw [← line_eq]
  intro a _
  have H := (entire hn hx hy ht hb v).analyticAt (a : ℂ)
  have G := (show AnalyticAt ℝ (line b t x y v) (a : ℂ) from H.restrictScalars).comp (Complex.ofRealCLM.analyticAt a)
  exact (Complex.reCLM.analyticAt _).comp G


theorem frequent (hn : 2 ≤ n) (hx : inside x) (hy : inside y) (ht : 0 < t)
    (hb : b ≠ 0) (v : State n) :
    ∃ᶠ a : ℝ in 𝓝 1, 0 < Bridge.pdf b t x y (a • v) := by
  by_contra H
  have h : (fun a : ℝ => Bridge.pdf b t x y (a • v)) =ᶠ[𝓝 1] fun _ => 0 := by
    filter_upwards [not_frequently.mp H] with a ha
    exact le_antisymm (le_of_not_gt ha) ((density_law hn hx hy ht hb).2.2 _)
  have he := (analytic hn hx hy ht hb v).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ (mem_univ _) h (mem_univ 0)
  simp only [zero_smul] at he
  exact (at_zero hn hx hy ht hb).ne' he

end FlagAreas.Positive
