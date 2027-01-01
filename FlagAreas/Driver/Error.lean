module

public import FlagAreas.Area.Main
public import FlagAreas.Area.Comparison

/-! The one-step error in the exponential compensation of a smooth increment. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}

variable [MetricSpace S] [CompactSpace S] {G : S → S → ℂ}

def gap (G : S → S → ℂ) (z : (S × ℝ) × S × ℝ) : ℂ :=
  G z.1.1 z.2.1 - G z.1.1 z.1.1 * Complex.exp (G z.1.1 z.1.1 * ↑(z.2.2-z.1.2))

abbrev box (S : Type*) (T : ℝ) := (univ : Set S) ×ˢ Icc (0:ℝ) T

omit [CompactSpace S] in
theorem gap_cont (h : Continuous (Function.uncurry G)) : Continuous (gap G) := by
  have H := h.comp (show Continuous (fun z : (S × ℝ) × S × ℝ => (z.1.1,z.2.1)) by fun_prop)
  have K := h.comp (show Continuous (fun z : (S × ℝ) × S × ℝ => (z.1.1,z.1.1)) by fun_prop)
  exact H.sub (K.mul (K.mul (by fun_prop)).cexp)

theorem gap_bound (h : Continuous (Function.uncurry G)) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ box S T ×ˢ box S T, ‖gap G z‖ ≤ C := by
  have hc : IsCompact (box S T) := isCompact_univ.prod isCompact_Icc
  obtain ⟨C,hC⟩ := (hc.prod hc).exists_bound_of_continuousOn (gap_cont h).continuousOn
  exact ⟨max C 0,le_max_right _ _,fun _ hz => (hC _ hz).trans (le_max_left _ _)⟩

theorem gap_small (h : Continuous (Function.uncurry G)) (M : Mesh T) (ht : 0 ≤ T)
    {w : ℝ → S} (hw : ContinuousOn w (Icc 0 T)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ j, j < M.size N → ∀ u ∈ Icc (M.time N j) (M.time N (j+1)),
      ‖gap G ((w (M.time N j),M.time N j),w u,u)‖ ≤ ε := by
  have hc : IsCompact (box S T) := isCompact_univ.prod isCompact_Icc
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((hc.prod hc).uniformContinuousOn_of_continuous (gap_cont h).continuousOn) ε he
  let z (u : ℝ) := (w u,u)
  filter_upwards [M.small ht (hw.prodMk continuousOn_id) hd] with N hN j hj u hu
  have hx : z (M.time N j) ∈ box S T := ⟨trivial,M.mem ht hj.le⟩
  have hy : z u ∈ box S T := ⟨trivial,(M.nonneg ht N j).trans hu.1,
    hu.2.trans (M.mem ht (Nat.succ_le_of_lt hj)).2⟩
  have H := hδ ( (z (M.time N j),z u)) ⟨hx,hy⟩
    ( (z (M.time N j),z (M.time N j))) ⟨hx,hx⟩
    (by simpa [Prod.dist_eq,z] using hN j hj u hu)
  simpa [gap,z] using H.le

omit [MetricSpace S] [CompactSpace S] in
theorem exp_integral (c : ℂ) (s t : ℝ) :
    (∫ u in s..t, c * Complex.exp (c * ↑(u-s))) = Complex.exp (c * ↑(t-s)) - 1 := by
  have H (u : ℝ) : HasDerivAt (fun v : ℝ => Complex.exp (c * ↑(v-s)))
      (c * Complex.exp (c * ↑(u-s))) u := by
    simpa [mul_comm] using (((hasDerivAt_id' u).sub_const s).ofReal_comp.const_mul c).cexp
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => H u) ((show Continuous (fun u : ℝ => c * Complex.exp (c * ↑(u-s))) by
      fun_prop).intervalIntegrable s t)

def oneError (G : S → S → ℂ) (w : ℝ → S) (a b : ℝ) :=
  (∫ u in a..b, G (w a) (w u)) - (Complex.exp (G (w a) (w a) * ↑(b-a)) - 1)

omit [CompactSpace S] in
theorem error_bound (h : Continuous (Function.uncurry G)) {w : ℝ → S} (hw : Continuous w)
    (ht : s ≤ t) {C : ℝ} (hb : ∀ u ∈ Icc s t, ‖gap G ((w s,s),w u,u)‖ ≤ C) :
    ‖oneError G w s t‖ ≤ C * (t-s) := by
  have hc : Continuous (fun u => G (w s) (w u)) := h.comp (continuous_const.prodMk hw)
  have he : Continuous (fun u : ℝ => G (w s) (w s) *
      Complex.exp (G (w s) (w s) * ↑(u-s))) := by fun_prop
  rw [oneError,← exp_integral,← intervalIntegral.integral_sub
    (hc.intervalIntegrable _ _) (he.intervalIntegrable _ _),
    ← abs_of_nonneg (sub_nonneg.mpr ht)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  rw [uIoc_of_le ht] at hu
  exact hb u ⟨hu.1.le,hu.2⟩

omit [CompactSpace S] in
theorem sum_error (h : Continuous (Function.uncurry G)) {w : ℝ → S} (hw : Continuous w)
    (M : Mesh T) (ht : 0 ≤ T) (N : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ j, j < M.size N → ∀ u ∈ Icc (M.time N j) (M.time N (j+1)),
      ‖gap G ((w (M.time N j),M.time N j),w u,u)‖ ≤ C) :
    ∑ j ∈ Finset.range (M.size N), ‖oneError G w (M.time N j) (M.time N (j+1))‖ ≤ C*T := by
  apply (Finset.sum_le_sum (s := Finset.range (M.size N))
    (fun j hj => error_bound h hw (M.step ht N j) (hb j (Finset.mem_range.mp hj)))).trans
  rw [← Finset.mul_sum,Finset.sum_range_sub,M.start,sub_zero]
  exact mul_le_mul_of_nonneg_left (M.bound ht N) hc


end FlagAreas.Driver
