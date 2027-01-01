module

public import FlagAreas.Simplex.Density

/-! Full support of the reference measure and of every positive-time Jacobi law. -/

open Filter Topology MeasureTheory Set Real
open FlagAreas.Endpoint

@[expose] public noncomputable section

namespace FlagAreas.Dirichlet

variable {n : ℕ}


variable {u x y : Coord n} {Q : ℝ → ProbabilityMeasure (Coord n)} {t : ℝ}
    {μ : Measure (Coord n)}

theorem Reference.test_int (ref : Reference μ) (hn : 0 < n) (u x : Coord n) (d : ℕ)
    (k : Index n) : Integrable (fun y => kernel u d x y * power k y) (law u μ) := by
  have := ref.probability u hn
  have hc : Continuous (fun y => kernel u d x y * power k y) :=
    ((kernel_cont u d).comp (continuous_const.prodMk continuous_id)).mul
      (by unfold power; fun_prop)
  obtain ⟨C,hC⟩ := compact_simplex.exists_bound_of_continuousOn hc.continuousOn
  exact (integrable_const C).mono' hc.measurable.aestronglyMeasurable
    ((ref.law_inside u).mono fun _ hz => hC _ hz.simplex)

theorem Reference.deviation (ref : Reference μ) (hn : 0 < n) (u : Coord n)
    (hx : Simplex x) (i : Fin n) :
    (∀ d, Integrable (fun y => kernel u d x y * (y i - x i)^2) (law u μ)) ∧
    Tendsto (fun d => ∫ y, kernel u d x y * (y i - x i)^2 ∂law u μ) atTop (𝓝 0) := by
  let k := raiseIdx 0 i
  let l := raiseIdx k i
  have he (d : ℕ) : (fun y => kernel u d x y * (y i - x i)^2) =
      fun y => kernel u d x y * power l y - (kernel u d x y * power k y) * (2 * x i) +
        (kernel u d x y * power 0 y) * (x i)^2 := by
    funext y
    simp only [l,k,power_raise,show power (0 : Index n) y = 1 by simp [power]]
    ring
  have hi := ref.test_int hn u x
  simp_rw [he]
  refine ⟨fun d => ((hi d l).sub ((hi d k).mul_const _)).add ((hi d 0).mul_const _),?_⟩
  have H (d : ℕ) := integral_add ((hi d l).sub ((hi d k).mul_const (2*x i)))
    ((hi d 0).mul_const (x i ^ 2))
  have h := ((average_limit u x l 0 hn hx).sub
    ((average_limit u x k 0 hn hx).mul_const (2 * x i))).add
      ((average_limit u x 0 0 hn hx).mul_const (x i ^ 2))
  have hz : power l x - power k x * (2 * x i) + power 0 x * x i ^ 2 = 0 := by
    simp only [l,k,power_raise,show power (0 : Index n) x = 1 by simp [power]]
    ring
  rw [hz] at h
  refine h.congr' (Eventually.of_forall fun d => ?_)
  dsimp only
  erw [H d,integral_sub (hi d l) ((hi d k).mul_const _),integral_mul_const,integral_mul_const,
    ref.kernel_test _ _ _ _ hn,ref.kernel_test _ _ _ _ hn,ref.kernel_test _ _ _ _ hn]


theorem Reference.near (ref : Reference μ) (hn : 0 < n) (u : Coord n)
    (hx : Simplex x) {p : Coord n → Prop} (hp : ∀ᵐ y ∂law u μ, p y)
    {ε : ℝ} (hε : 0 < ε) : ∃ y, inside y ∧ p y ∧ dist y x < ε := by
  by_contra! h
  have H := tendsto_finsetSum (f := fun i d =>
    ∫ y, kernel u d x y * (y i - x i)^2 ∂law u μ) Finset.univ
    (fun i _ => (ref.deviation hn u hx i).2)
  simp only [Finset.sum_const_zero] at H
  obtain ⟨d,hd⟩ := (H.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
  have hm := ref.kernel_mass u x d hn hx
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hj (i : Fin n) (_ : i ∈ Finset.univ) := (ref.deviation hn u hx i).1 d
  apply not_le.mpr hd
  rw [← integral_finsetSum _ hj]
  calc
    ε ^ 2 = ∫ y, kernel u d x y * ε ^ 2 ∂law u μ := by rw [integral_mul_const,hm,one_mul]
    _ ≤ _ := by
      apply integral_mono_ae (hi.mul_const _) (integrable_finsetSum _ hj)
      filter_upwards [ref.law_inside u,hp] with y hy hpy
      have hh := not_lt.mpr (h y hy hpy)
      rw [dist_pi_lt_iff hε] at hh
      push Not at hh
      obtain ⟨i,hi⟩ := hh
      rw [Real.dist_eq] at hi
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (kernel_nonneg u x y d hn hx hy.simplex)
      have hs := pow_le_pow_left₀ hε.le hi 2
      rw [sq_abs] at hs
      exact hs.trans (Finset.single_le_sum (f := fun j => (y j - x j)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))


theorem law_near (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (ht : 0 < t)
    (hy : Simplex y) {p : Coord n → Prop} (hp : ∀ᵐ z ∂(Q t : Measure _), p z)
    {ε : ℝ} (hε : 0 < ε) : ∃ z, inside z ∧ p z ∧ dist z y < ε := by
  obtain ⟨ν,_,ref⟩ := reference_exists hn
  rw [q_density ref h hn hx ht,ae_withDensity_iff (q_meas h hn hx ht).ennreal_ofReal] at hp
  refine ref.near hn u hy ?_ hε
  filter_upwards [ref.law_inside u,hp] with z hz h'
  exact h' (ENNReal.ofReal_pos.mpr (q_pos h hn hx ht hz.simplex)).ne'

theorem ball_pos (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (ht : 0 < t)
    (hy : Simplex y) {ε : ℝ} (hε : 0 < ε) :
    0 < (Q t : Measure _).real (Metric.ball y ε) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro he
  have H : ∀ᵐ z ∂(Q t : Measure _), z ∉ Metric.ball y ε := by simpa [ae_iff] using! he
  obtain ⟨z,_,hz,hz'⟩ := law_near h hn hx ht hy H hε
  exact hz hz'

theorem extend_le (h : JacobiLaw u x Q) (hn : 0 < n) (hx : Simplex x) (ht : 0 < t)
    {f : Coord n → ℝ} {a : ℝ} (hc : ContinuousOn f {z | inside z})
    (hp : ∀ᵐ z ∂(Q t : Measure _), f z ≤ a) (hy : inside y) : f y ≤ a := by
  by_contra! h'
  obtain ⟨ε,hε,he⟩ := Metric.continuousWithinAt_iff.mp (hc y hy) (f y - a) (sub_pos.mpr h')
  obtain ⟨z,hz,hp',hz'⟩ := law_near h hn hx ht hy.simplex hp hε
  have H := he hz hz'
  rw [Real.dist_eq,abs_lt] at H
  linarith

theorem extend_eq {E : Type*} [MetricSpace E] (h : JacobiLaw u x Q) (hn : 0 < n)
    (hx : Simplex x) (ht : 0 < t) {f g : Coord n → E}
    (hf : ContinuousOn f {z | inside z}) (hg : ContinuousOn g {z | inside z})
    (hp : f =ᵐ[(Q t : Measure _)] g) (hy : inside y) : f y = g y := by
  apply dist_le_zero.mp
  have hc : ContinuousOn (fun z => dist (f z) (g z)) {z | inside z} :=
    continuous_dist.comp_continuousOn (hf.prodMk hg)
  exact extend_le h hn hx ht hc (hp.mono fun _ e => by simp [e]) hy

end FlagAreas.Dirichlet
