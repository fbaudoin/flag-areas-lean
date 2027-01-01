module

public import FlagAreas.Strong.Approx

/-! Prediction from any subfiltration retaining the drivers and initial frame. -/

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
variable {𝒢 : Filtration ℝ≥0 m} {Q : Data n Ω}

def Seen (𝒢 : Filtration ℝ≥0 m) (Q : Data n Ω) (T : ℝ) :=
  ∀ L s, s ∈ Icc 0 T → Measurable[𝒢 s.toNNReal] (Q L s)

theorem Seen.update_meas (h : Seen 𝒢 Q T)
    (hb : ∀ i j t, 0 ≤ t → Measurable[𝒢 t.toNNReal] (B i j t))
    (ht : t ∈ Icc 0 T) (L : Probe n) (M : Mesh t) (N : ℕ) :
    Measurable[𝒢 t.toNNReal] (update Q B a L M N) := by
  have K (s : ℝ) (hs : s ∈ Icc 0 t) (L) : Measurable[𝒢 t.toNNReal] (Q L s) :=
    (h L s ⟨hs.1,hs.2.trans ht.2⟩).mono (𝒢.mono (Real.toNNReal_mono hs.2)) le_rfl
  have G i j (s : ℝ) (hs : s ∈ Icc 0 t) : Measurable[𝒢 t.toNNReal] (B i j s) :=
    (hb i j s hs.1).mono (𝒢.mono (Real.toNNReal_mono hs.2)) le_rfl
  let _ := 𝒢 t.toNNReal
  unfold update sum left
  apply Measurable.add
  · apply Finset.measurable_fun_sum
    intro i _
    apply Finset.measurable_fun_sum
    intro j _
    apply Finset.measurable_fun_sum
    intro k hk
    have e := Finset.mem_range.mp hk
    exact (K _ (M.mem ht.1 e.le) _).mul
      ((G i j _ (M.mem ht.1 e)).sub (G i j _ (M.mem ht.1 e.le)))
  · apply Finset.measurable_fun_sum
    intro k hk
    exact (K _ (M.mem ht.1 (Finset.mem_range.mp hk).le) _).mul_const _

theorem predict (p : ContinuousFrame P ℱ U) (b : Brownian P ℱ B c)
    (u : Ito P U B a) (hg : 𝒢 ≤ ℱ)
    (hb : ∀ i j t, 0 ≤ t → Measurable[𝒢 t.toNNReal] (B i j t))
    (h0 : ∀ L, Measurable[𝒢 0] (obs U L 0))
    (hR : 0 < R) (hd : 0 < d) (hd' : 4 * budget c a T ≤ d)
    (mQ : Seen 𝒢 Q T) (h : Estimate P (obs U - Q) T d R)
    (L : Probe n) (ht : t ∈ Icc 0 T) :
    ∃ Y, Measurable[𝒢 t.toNNReal] Y ∧
      Bound P (fun x => obs U L t x - Y x) (R * (3/4) * ‖L‖^2 * Real.exp (d*t)) := by
  by_cases e : L = 0
  · subst L
    refine ⟨fun _ => 0,?_,?_⟩
    · let _ := 𝒢 t.toNNReal
      exact measurable_const
    · change Bound P (fun _ => (0:ℝ) - 0) _
      simp only [sub_zero]
      exact ⟨memLp_const _,by simp⟩
  let M := Mesh.uniform t
  let Z := fun i x => update (obs U) B a L M i x + obs U L 0 x
  let Y := fun i x => update Q B a L M i x + obs U L 0 x
  have mz (i) : Measurable (Z i) := by
    have f : Seen ℱ (obs U) T := fun L _ hs => observed p L hs.1
    exact ((f.update_meas b.adapted ht L M i).mono (ℱ.le _) le_rfl).add
      ((observed p L le_rfl).mono (ℱ.le _) le_rfl)
  have hz : TendstoInMeasure P Z atTop (obs U L t) := by
    have c0 : TendstoInMeasure P (fun _ : ℕ => obs U L 0) atTop (obs U L 0) := by
      simp [tendstoInMeasure_iff_measureReal_norm]
      intro ε he
      simp [he.not_ge]
    simpa only [Z,sub_add_cancel] using Driver.add (updates p u L ht.1 M) c0
  have hm : Seen ℱ (obs U - Q) T :=
    fun L s hs => (observed p L hs.1).sub ((mQ L s hs).mono (hg _) le_rfl)
  have E (i) : Bound P (fun x => Z i x - Y i x) (R * ‖L‖^2 * Real.exp (d*t) / 2) := by
    have K := contract b hR.le hd hd' hm h L ht M i
    rw [difference] at K
    simp only [Z,Y,add_sub_add_right_eq_sub]
    exact K.mono (le_of_eq (by ring))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (L.continuous.comp (continuous_subtypeVal (p := fun W : Mat n =>
      W ∈ Matrix.unitaryGroup (Fin n) ℂ))).continuousOn
  have hk (x) : |obs U L t x| ≤ max 0 C := (hC (U t x) (mem_univ _)).trans (le_max_right _ _)
  have hl : 0 < ‖L‖ := by
    let : NormedAddCommGroup (Probe n) := ContinuousLinearMap.toNormedAddCommGroup
    exact norm_pos_iff.mpr e
  obtain ⟨i,hi⟩ := approximate (le_max_left 0 C) hk
    ((observed p L ht.1).mono (ℱ.le _) le_rfl) mz hz (by positivity) E
  refine ⟨fun x => clip (max 0 C) (Y i x),?_,hi.mono (le_of_eq (by ring))⟩
  have hy : Measurable[𝒢 t.toNNReal] (Y i) :=
    (mQ.update_meas hb ht L M i).add ((h0 L).mono (𝒢.mono bot_le) le_rfl)
  let _ := 𝒢 t.toNNReal
  exact measurable_const.max (measurable_const.min hy)


theorem probe_version (p : ContinuousFrame P ℱ U) (b : Brownian P ℱ B c)
    (u : Ito P U B a) (hg : 𝒢 ≤ ℱ)
    (hb : ∀ i j t, 0 ≤ t → Measurable[𝒢 t.toNNReal] (B i j t))
    (h0 : ∀ L, Measurable[𝒢 0] (obs U L 0))
    (L : Probe n) (ht : 0 ≤ t) :
    ∃ Z, Measurable[𝒢 t.toNNReal] Z ∧ obs U L t =ᵐ[P] Z := by
  let d := 4 * budget c a t + 1
  have hd : 0 < d := by have := budget_nonneg c a ht; unfold d; positivity
  obtain ⟨R,hR,h⟩ := initial p t hd.le
  let r := fun k : ℕ => (R+1) * (3/4)^k
  have H (k) : ∃ Q : Data n Ω, Seen 𝒢 Q t ∧ Estimate P (obs U - Q) t d (r k) := by
    induction k with
    | zero =>
      refine ⟨0,fun _ s _ => ?_,?_⟩
      · let _ := 𝒢 s.toNNReal
        exact measurable_const
      · rw [sub_zero]
        intro L s hs
        refine (h L s hs).mono ?_
        simp only [r,pow_zero,mul_one]
        gcongr
        linarith
    | succ k ih =>
      obtain ⟨Q,hq,e⟩ := ih
      have hi (L) (s) (hs : s ∈ Icc 0 t) := predict p b u hg hb h0 (R := r k) (by unfold r; positivity)
        hd (by unfold d; linarith) hq e L hs
      choose! Y hy ey using hi
      refine ⟨Y,hy,?_⟩
      intro L s hs
      rw [show r (k+1) = r k * (3/4) by unfold r; rw [pow_succ,mul_assoc]]
      exact ey L s hs
  choose Q hq e using H
  have K := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  apply version (fun k => hq k L t ⟨ht,le_rfl⟩) _ (fun k => e k L t ⟨ht,le_rfl⟩)
  simpa only [zero_mul,mul_zero] using
    (((K.const_mul (R+1)).mul_const (‖L‖^2)).mul_const (Real.exp (d*t)))

end FlagAreas.Strong
