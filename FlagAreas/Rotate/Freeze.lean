module

public import FlagAreas.Driver.Ratios

/-! Conditional Fourier factors for predictable rotations of Brownian increments. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Rotate

open Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {r : Fin n} {φ : Mat n → ℝ} {K : Coefficients n} {δ : ℝ}


abbrev Vector (n : ℕ) := Axes n → ℝ

def dot (u v : Vector n) := ∑ i, u i * v i

def rate (c : Rates n) (u : Vector n) := (∑ i, (c i : ℝ) * (u i)^2) / 2

theorem gaussian_dot (c : Rates n) (r : ℝ≥0) (u : Vector n) :
    (∫ v, wave (dot u v) ∂gaussian c r) = ↑(Real.exp (-rate c u * r)) := by
  let w : EuclideanSpace ℝ (Axes n) := WithLp.toLp 2 u
  have E : (∫ v, wave (dot u v) ∂gaussian c r) =
      charFun ((gaussian c r).map (WithLp.toLp 2)) w := by
    rw [charFun_apply,integral_map (WithLp.measurable_toLp _ _).aemeasurable (by fun_prop)]
    simp [PiLp.inner_apply,dot,wave,w]
  rw [E,gaussian,charFun_pi,Complex.ofReal_exp]
  simp only [ProbabilityTheory.charFun_gaussianReal,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,
    ← Complex.exp_sum]
  congr 1
  unfold rate
  push_cast
  simp only [Finset.sum_neg_distrib,Finset.sum_div,neg_mul,Finset.sum_mul]
  congr 2
  funext i
  simp only [w]
  ring

omit [IsProbabilityMeasure P] in
theorem delta_meas (b : Brownian P ℱ B c) (hs : 0 ≤ s) (ht : s ≤ t) :
    Measurable[ℱ t.toNNReal] (delta B s t) := by
  have hb := b.adapted
  let _ := ℱ t.toNNReal
  exact Measurable.of_eval fun i => (hb i.1 i.2 t (hs.trans ht)).sub
    ((hb _ _ s hs).mono (ℱ.mono (Real.toNNReal_mono ht)) le_rfl)

theorem split (b : Brownian P ℱ B c) (hs : 0 ≤ s) (ht : s ≤ t)
    [MeasurableSpace S] {Y : Ω → S} (hy : Measurable[ℱ s.toNNReal] Y) :
    P.map (fun x => (Y x, delta B s t x)) =
      (P.map Y).prod (gaussian c (t-s).toNNReal) := by
  have hm := hy.mono (ℱ.le _) le_rfl
  have hd := (delta_meas b hs ht).mono (ℱ.le _) le_rfl
  symm
  apply Measure.prod_eq
  intro E F hE hF
  rw [Measure.map_apply (hm.prodMk hd) (hE.prod hF),Measure.map_apply hm hE]
  have H := congrArg (fun μ : Measure (Vector n) => μ F) (b.law hs ht (hy hE))
  simp only [Measure.map_apply hd hF,Measure.restrict_apply (hd hF),smul_apply,
    smul_eq_mul] at H
  rw [← H,inter_comm]
  rfl

theorem predict (b : Brownian P ℱ B c) (hs : 0 ≤ s) (ht : s ≤ t)
    {Y : Ω → Vector n} {Z : Ω → ℂ}
    (hy : Measurable[ℱ s.toNNReal] Y) (hz : Measurable[ℱ s.toNNReal] Z)
    (hb : ∀ x, ‖Z x‖ ≤ 1) (he : ∀ᵐ x ∂P, rate c (Y x) = a) :
    (∫ x, Z x * wave (dot (Y x) (delta B s t x)) ∂P) =
      (∫ x, Z x ∂P) * ↑(Real.exp (-a*(t-s))) := by
  let R (x : Ω) := (Z x,Y x)
  let f (z : (ℂ × Vector n) × Vector n) := z.1.1 * wave (dot z.1.2 z.2)
  have hc : Continuous f := by unfold f wave dot; fun_prop
  have hr : Measurable[ℱ s.toNNReal] R := by
    let _ := ℱ s.toNNReal
    exact hz.prodMk hy
  have hm := hr.mono (ℱ.le _) le_rfl
  have hd := (delta_meas b hs ht).mono (ℱ.le _) le_rfl
  have hi : Integrable f ((P.map R).prod (gaussian c (t-s).toNNReal)) := by
    rw [← split b hs ht hr]
    apply (integrable_map_measure hc.aestronglyMeasurable
      (hm.prodMk hd).aemeasurable).mpr
    exact (integrable_const (1:ℝ)).mono' (by fun_prop)
      (.of_forall fun x => by simpa [f,R,norm_mul,wave_norm] using hb x)
  change (∫ x, f (R x,delta B s t x) ∂P) = _
  rw [← integral_map (hm.prodMk hd).aemeasurable hc.aestronglyMeasurable,split b hs ht hr,
    integral_prod _ hi,integral_map hm.aemeasurable hi.integral_prod_left.aestronglyMeasurable,
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  simp only [f,R,integral_const_mul,gaussian_dot,hx,Real.coe_toNNReal _ (sub_nonneg.mpr ht)]


variable {R : ℝ → Ω → Vector n}

def Observed (ℱ : Filtration ℝ≥0 m) (R : ℝ → Ω → Vector n) : Prop :=
  ∀ t, 0 ≤ t → Measurable[ℱ t.toNNReal] (R t)

def running (R : ℝ → Ω → Vector n) (B : Noise n Ω) (s : ℝ) (M : Mesh T)
    (N j : ℕ) (x : Ω) :=
  ∑ i ∈ Finset.range j, dot (R (M.time N i+s) x)
    (delta B (M.time N i+s) (M.time N (i+1)+s) x)

omit [IsProbabilityMeasure P] in
theorem running_meas (b : Brownian P ℱ B c) (h : Observed ℱ R)
    (hs : 0 ≤ s) (ht : 0 ≤ T) (M : Mesh T) (N j : ℕ) :
    Measurable[ℱ (M.time N j+s).toNNReal] (running R B s M N j) := by
  have H (i : ℕ) (hi : i < j) : Measurable[ℱ (M.time N j+s).toNNReal]
      (fun x => dot (R (M.time N i+s) x) (delta B (M.time N i+s) (M.time N (i+1)+s) x)) := by
    have hm (l : ℕ) (hl : l ≤ j) :=
      ℱ.mono (Real.toNNReal_mono (add_le_add_left (M.mono ht N hl) s))
    have ha := add_nonneg (M.nonneg ht N i) hs
    have hu := (h _ ha).mono (hm i hi.le) le_rfl
    have hv := (delta_meas b ha (add_le_add_left (M.step ht N i) s)).mono
      (hm (i+1) hi) le_rfl
    have hc : Continuous (Function.uncurry (dot (n := n))) := by
      unfold Function.uncurry dot; fun_prop
    let _ := ℱ (M.time N j+s).toNNReal
    exact hc.measurable.comp (hu.prodMk hv)
  let _ := ℱ (M.time N j+s).toNNReal
  exact Finset.measurable_fun_sum _ fun i hi => H i (Finset.mem_range.mp hi)

theorem running_mean (b : Brownian P ℱ B c) (h : Observed ℱ R)
    (he : ∀ t, 0 ≤ t → ∀ᵐ x ∂P, rate c (R t x) = a)
    (hs : 0 ≤ s) (ht : 0 ≤ T) (hA : MeasurableSet[ℱ s.toNNReal] A)
    (M : Mesh T) (N j : ℕ) :
    (∫ x in A, wave (running R B s M N j x) ∂P) =
      ↑(P.real A) * ↑(Real.exp (-a*M.time N j)) := by
  have hm := ℱ.le _ _ hA
  induction j with
  | zero => simp [running,wave,M.start,Complex.real_smul]
  | succ j ih =>
    let Z := A.indicator (fun x => wave (running R B s M N j x))
    have hw : Continuous wave := by unfold wave; fun_prop
    have hj := M.nonneg ht N j
    have hs' := add_nonneg hj hs
    have hz : Measurable[ℱ (M.time N j+s).toNNReal] Z := by
      have ha := ℱ.mono (Real.toNNReal_mono (show s ≤ M.time N j+s by linarith)) _ hA
      have hk := running_meas b h hs ht M N j
      let _ := ℱ (M.time N j+s).toNNReal
      exact (hw.measurable.comp hk).indicator ha
    have hb (x : Ω) : ‖Z x‖ ≤ 1 := by
      by_cases hx : x ∈ A <;> simp [Z,hx,wave_norm]
    have K := predict b hs' (add_le_add_left (M.step ht N j) s) (h _ hs') hz hb (he _ hs')
    simp only [Z,integral_indicator hm,ih,add_sub_add_right_eq_sub] at K
    simp only [running,Finset.sum_range_succ,wave_add]
    rw [← integral_indicator hm]
    refine Eq.trans (integral_congr_ae ?_) (K.trans ?_)
    · filter_upwards with x
      by_cases hx : x ∈ A <;> simp [hx,running]
    rw [mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
    congr 3
    ring


theorem final_mean (b : Brownian P ℱ B c) (h : Observed ℱ R)
    (he : ∀ t, 0 ≤ t → ∀ᵐ x ∂P, rate c (R t x) = a)
    (hs : 0 ≤ s) (ht : 0 ≤ T) (hA : MeasurableSet[ℱ s.toNNReal] A)
    (M : Mesh T) {Y : Ω → ℝ}
    (hy : TendstoInMeasure P (fun N => running R B s M N (M.size N)) atTop Y) :
    (∫ x in A, wave (Y x) ∂P) = ↑(P.real A) * ↑(Real.exp (-a*T)) := by
  obtain ⟨k,hk,h'⟩ := hy.exists_seq_tendsto_ae
  have hc : Continuous wave := by unfold wave; fun_prop
  have H := tendsto_integral_of_dominated_convergence (μ := P.restrict A) (f := fun x => wave (Y x))
    (F := fun i x => wave (running R B s M (k i) (M.size (k i)) x)) (fun _ => (1:ℝ))
    (fun i => (hc.measurable.comp ((running_meas b h hs ht M (k i) _).mono
      (ℱ.le _) le_rfl)).aestronglyMeasurable)
    (integrable_const _) (fun _ => .of_forall fun _ => (wave_norm _).le)
    (ae_restrict_of_ae (h'.mono fun _ hx => (hc.tendsto _).comp hx))
  refine tendsto_nhds_unique H (tendsto_const_nhds.congr' ?_)
  filter_upwards [hk.tendsto_atTop.eventually M.finish] with i hi
  rw [running_mean b h he hs ht hA,hi]

end FlagAreas.Rotate
