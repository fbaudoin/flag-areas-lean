module

public import FlagAreas.Strong.Unique

/-! Approximation of a bounded probability limit by observations on a smaller σ-field. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Strong

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {B : Noise n Ω}
    {s t : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P]
    {c : Rates n}

open ProbabilityTheory

variable {a d R T : ℝ} {V : ℝ → Ω → Frame n}

def clip (K y : ℝ) := max (-K) (min K y)

theorem clip_bound {K : ℝ} (hk : 0 ≤ K) (y : ℝ) : |clip K y| ≤ K :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clip_dist (K y z : ℝ) : |clip K y - clip K z| ≤ |y-z| := by
  unfold clip
  simp only [abs_eq_max_neg]
  grind

theorem approximate {X : Ω → ℝ} {Y Z : ℕ → Ω → ℝ} {K : ℝ} (hk : 0 ≤ K)
    (hx : ∀ x, |X x| ≤ K) (mx : Measurable X) (mz : ∀ i, Measurable (Z i))
    (h : TendstoInMeasure P Z atTop X) (hR : 0 < R)
    (e : ∀ i, Bound P (fun x => Z i x - Y i x) (R/2)) :
    ∃ i, Bound P (fun x => X x - clip K (Y i x)) (R * (3/4)) := by
  obtain ⟨k,_,he⟩ := h.exists_seq_tendsto_ae
  let f := fun i x => (X x - clip K (Z (k i) x))^2
  have hm (i) : Measurable (f i) :=
    (mx.sub (measurable_const.max (measurable_const.min (mz (k i))))).pow_const _
  have hb (i) : ∀ᵐ x ∂P, ‖f i x‖ ≤ (2*K)^2 := by
    refine ae_of_all _ fun x => ?_
    dsimp [f]
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (abs_sub _ _).trans ((add_le_add (hx x) (clip_bound hk _)).trans (by linarith))
  have hi (i) : Integrable (f i) P :=
    (integrable_const _).mono' (hm i).aestronglyMeasurable (hb i)
  have ht : ∀ᵐ x ∂P, Tendsto (fun i => f i x) atTop (𝓝 0) := by
    filter_upwards [he] with x hx'
    have hc : Continuous (clip K) := continuous_const.max (continuous_const.min continuous_id)
    have E := ((hc.continuousAt.tendsto.comp hx').const_sub (X x)).pow 2
    have eq : clip K (X x) = X x := by
      rw [clip,min_eq_right (abs_le.mp (hx x)).2,max_eq_right (abs_le.mp (hx x)).1]
    simpa only [Function.comp_apply,eq,sub_self,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow] using E
  have lim := tendsto_integral_of_dominated_convergence _
    (fun i => (hm i).aestronglyMeasurable) (integrable_const _) hb ht
  rw [integral_zero] at lim
  obtain ⟨i,hi'⟩ := (lim.eventually (gt_mem_nhds (show (0:ℝ) < R/40 by positivity))).exists
  refine ⟨k i,?_⟩
  let W := fun x => X x - clip K (Y (k i) x)
  have hy : AEMeasurable (Y (k i)) P := by
    simpa only [show (fun x => Z (k i) x - Y (k i) x) = Z (k i) - Y (k i) from rfl,sub_sub_cancel] using (mz (k i)).aemeasurable.sub (e (k i)).mem.aestronglyMeasurable.aemeasurable
  have mw : AEStronglyMeasurable W P :=
    (mx.aemeasurable.sub (aemeasurable_const.max (aemeasurable_const.min hy))).aestronglyMeasurable
  have iw : MemLp W 2 P := by
    apply MemLp.of_bound mw (2*K)
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans ((add_le_add (hx x) (clip_bound hk _)).trans (by linarith))
  have ig := (e (k i)).mem.integrable_sq
  refine ⟨iw,?_⟩
  refine (integral_mono iw.integrable_sq (((hi i).const_mul 5).add (ig.const_mul (5/4)))
    fun x => ?_).trans ?_
  · have E := pow_le_pow_left₀ (abs_nonneg _) (clip_dist K (Z (k i) x) (Y (k i) x)) 2
    rw [sq_abs,sq_abs] at E
    simp only [Pi.add_apply,W,f]
    nlinarith [sq_nonneg (4 * (X x - clip K (Z (k i) x)) -
      (clip K (Z (k i) x) - clip K (Y (k i) x)))]
  rw [integral_add' ((hi i).const_mul _) (ig.const_mul _),integral_const_mul,integral_const_mul]
  linarith [(e (k i)).le]


theorem version {X : Ω → ℝ} {Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} {m' : MeasurableSpace Ω}
    (hm : ∀ i, Measurable[m'] (Y i)) (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ i, Bound (m := m) P (fun x => X x - Y i x) (r i)) :
    ∃ Z, Measurable[m'] Z ∧ X =ᵐ[P] Z := by
  let _ := m
  have H : TendstoInMeasure P Y atTop X := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε he
    have e := hr.div_const (ε^2)
    rw [zero_div] at e
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_) e
    rw [le_div_iff₀ (by positivity : 0 < ε^2),mul_comm]
    refine le_trans ?_ (h i).le
    refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg ε)).trans
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (h i).mem.integrable_sq (ε^2))
    intro x hx
    change ε ≤ ‖Y i x - X x‖ at hx
    rw [norm_sub_rev,Real.norm_eq_abs] at hx
    change ε^2 ≤ (X x - Y i x)^2
    rw [← sq_abs (X x - Y i x)]
    exact pow_le_pow_left₀ he.le hx 2
  obtain ⟨k,_,hk⟩ := H.exists_seq_tendsto_ae
  refine ⟨fun x => limsup (fun i => Y (k i) x) atTop,?_,hk.mono fun _ hx => hx.limsup_eq.symm⟩
  let _ := m'
  exact Measurable.limsup (f := fun i => Y (k i)) fun i => hm (k i)

end FlagAreas.Strong
