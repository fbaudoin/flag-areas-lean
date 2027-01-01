module

public import FlagAreas.Strong.Isometry

/-! Quadratic estimates in an exponentially weighted norm on a finite horizon. -/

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

structure Bound (P : Measure Ω) (X : Ω → ℝ) (r : ℝ) : Prop where
  mem : MemLp X 2 P
  le : (∫ x, (X x)^2 ∂P) ≤ r

variable {X Y : Ω → ℝ} {a d R : ℝ}

omit [IsProbabilityMeasure P] in
theorem Bound.mono (h : Bound P X a) (e : a ≤ d) : Bound P X d := ⟨h.mem,h.le.trans e⟩

omit [IsProbabilityMeasure P] in
theorem Bound.add (h : Bound P X a) (g : Bound P Y d) :
    Bound P (fun x => X x + Y x) (2 * (a+d)) := by
  have H : MemLp (fun x => X x + Y x) 2 P := h.mem.add g.mem
  refine ⟨H,?_⟩
  have hi := h.mem.integrable_sq.add g.mem.integrable_sq
  refine (integral_mono H.integrable_sq (hi.const_mul 2) (fun x => ?_)).trans ?_
  · simp only [Pi.add_apply]
    nlinarith [sq_nonneg (X x - Y x)]
  rw [integral_const_mul,integral_add' h.mem.integrable_sq g.mem.integrable_sq]
  gcongr
  · exact h.le
  · exact g.le

omit [IsProbabilityMeasure P] in
theorem weighted {ι : Type*} (S : Finset ι) {Z : ι → Ω → ℝ} {r w : ι → ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (h : ∀ i ∈ S, Bound P (Z i) (r i)) :
    Bound P (fun x => ∑ i ∈ S, Z i x * w i) ((∑ i ∈ S, w i) * ∑ i ∈ S, r i * w i) := by
  have H : MemLp (fun x => ∑ i ∈ S, Z i x * w i) 2 P :=
    memLp_finsetSum S (f := fun i x => Z i x * w i) fun i hi => (h i hi).mem.mul_const _
  have K : ∀ i ∈ S, Integrable (fun x => (Z i x)^2 * w i) P :=
    fun i hi => (h i hi).mem.integrable_sq.mul_const _
  refine ⟨H,?_⟩
  have hi := (integrable_finsetSum S K).const_mul (∑ i ∈ S, w i)
  refine (integral_mono H.integrable_sq hi (fun x => ?_)).trans ?_
  · exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S hw
      (g := fun i => (Z i x)^2 * w i) (fun i hi => mul_nonneg (sq_nonneg _) (hw i hi))
      (fun i _ => by exact le_of_eq (by ring))
  rw [integral_const_mul,integral_finsetSum _ K]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (Finset.sum_nonneg hw)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (h i hi).le (hw i hi)

omit [IsProbabilityMeasure P] in
theorem family {Z : Fin n → Ω → ℝ} {r : Fin n → ℝ} (h : ∀ i, Bound P (Z i) (r i)) :
    Bound P (fun x => ∑ i, Z i x) (n * ∑ i, r i) := by
  simpa using weighted Finset.univ (w := fun _ => 1) (fun _ _ => zero_le_one) (fun i _ => h i)

theorem exp_sum (hd : 0 < d) (ht : 0 ≤ t) (M : Mesh t) (N : ℕ) :
    (∑ i ∈ Finset.range (M.size N), Real.exp (d * M.time N i) *
      (M.time N (i+1) - M.time N i)) ≤ Real.exp (d*t) / d := by
  rw [le_div_iff₀ hd,Finset.sum_mul]
  let F := fun i => Real.exp (d * M.time N i)
  refine (Finset.sum_le_sum (g := fun i => F (i+1) - F i) fun i _ => ?_).trans ?_
  · dsimp [F]
    have K := Real.add_one_le_exp (d * M.time N (i+1) - d * M.time N i)
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at K
    linarith
  rw [Finset.sum_range_sub]
  exact (sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (M.bound ht N) hd.le))


theorem noise_bound (b : Brownian P ℱ B c) (hd : 0 < d) (ht : 0 ≤ t) (hR : 0 ≤ R)
    {H : ℝ → Ω → ℝ} (hh : ∀ s ∈ Icc 0 t, Measurable[ℱ s.toNNReal] (H s))
    (ih : ∀ s ∈ Icc 0 t, Bound P (H s) (R * Real.exp (d*s)))
    (i j : Fin n) (M : Mesh t) (N : ℕ) :
    Bound P (sum H (B i j) M N (M.size N))
      (R * c (i,j) * (Real.exp (d*t) / d)) := by
  obtain ⟨_,h,e⟩ := isometry b ht M hh (fun s hs => (ih s hs).mem) i j N _ le_rfl
  refine ⟨h,?_⟩
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_sum hd ht M N) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have h' := (ih _ (M.mem ht (Finset.mem_range.mp hl).le)).le
  have hp := sub_nonneg.mpr (M.step ht N l)
  exact (mul_le_mul_of_nonneg_right h' (mul_nonneg (c (i,j)).coe_nonneg hp)).trans
    (le_of_eq (by ring))

omit [IsProbabilityMeasure P] in
theorem drift_bound {T : ℝ} (hd : 0 < d) (ht : 0 ≤ t) (hT : t ≤ T) (hR : 0 ≤ R)
    {H : ℝ → Ω → ℝ} (ih : ∀ s ∈ Icc 0 t, Bound P (H s) (R * Real.exp (d*s)))
    (M : Mesh t) (N : ℕ) :
    Bound P (fun x => left (fun s => H s x) M N) (T * (R * (Real.exp (d*t) / d))) := by
  let w := fun i => M.time N (i+1) - M.time N i
  have hw : ∀ i ∈ Finset.range (M.size N), 0 ≤ w i := fun i _ => sub_nonneg.mpr (M.step ht N i)
  apply (weighted _ hw (Z := fun i => H (M.time N i))
    (r := fun i => R * Real.exp (d * M.time N i))
    (fun _ hi => ih _ (M.mem ht (Finset.mem_range.mp hi).le))).mono
  have h : (∑ i ∈ Finset.range (M.size N), w i) ≤ T := by
    unfold w
    rw [Finset.sum_range_sub,M.start,sub_zero]
    exact (M.bound ht N).trans hT
  refine mul_le_mul h ?_ (Finset.sum_nonneg fun i hi => mul_nonneg (by positivity) (hw i hi))
    (ht.trans hT)
  simp_rw [mul_assoc,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (exp_sum hd ht M N) hR


omit [IsProbabilityMeasure P] in
theorem Bound.limit {Z : ℕ → Ω → ℝ} (h : ∀ i, Bound P (Z i) R)
    (hy : MemLp Y 2 P) (e : TendstoInMeasure P Z atTop Y) : Bound P Y R := by
  obtain ⟨k,_,hk⟩ := e.exists_seq_tendsto_ae
  let f := fun i x => min ((Z (k i) x)^2) ((Y x)^2)
  have hm (i) : AEStronglyMeasurable (f i) P :=
    ((h (k i)).mem.integrable_sq.1.aemeasurable.min hy.integrable_sq.1.aemeasurable).aestronglyMeasurable
  have hb (i) : ∀ᵐ x ∂P, ‖f i x‖ ≤ (Y x)^2 := by
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ f i x from le_min (sq_nonneg _) (sq_nonneg _))]
    exact min_le_right _ _
  have E : ∀ᵐ x ∂P, Tendsto (fun i => f i x) atTop (𝓝 ((Y x)^2)) := by
    filter_upwards [hk] with x hx
    have E' := (hx.pow 2).min (tendsto_const_nhds (x := (Y x)^2))
    rw [min_self] at E'
    exact E'
  refine ⟨hy,le_of_tendsto (tendsto_integral_of_dominated_convergence _
    hm hy.integrable_sq hb E) (Eventually.of_forall fun i => ?_)⟩
  exact (integral_mono (hy.integrable_sq.mono' (hm i) (hb i))
    (h (k i)).mem.integrable_sq (fun x => min_le_left _ _)).trans (h (k i)).le

end FlagAreas.Strong
