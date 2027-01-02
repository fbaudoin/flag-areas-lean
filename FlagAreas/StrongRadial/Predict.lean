module

public import FlagAreas.StrongRadial.Unique

/-! Predicting each radial coordinate from a smaller filtration. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongRadial

open FlagAreas.Strong (Bound)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ 𝒢 : Filtration ℝ≥0 m} {X Y : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t T d R δ : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P] {c : Rates n}


variable {S : ℝ → Set Ω} {Y' : ℝ → Ω → Coord n} {B' : Noise n Ω}

omit [IsProbabilityMeasure P] in
theorem Solution.initial_meas (p : Solution P ℱ X B c) :
    Measurable[ℱ 0] (X 0) := by
  have H := p.seen 0 le_rfl
  rwa [Real.toNNReal_zero] at H

theorem predict (p : Solution P ℱ X B c) (g : Guard P ℱ X δ S)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (hg : 𝒢 ≤ ℱ) (hb : Upper 𝒢 B)
    (h0 : Measurable[𝒢 0] (X 0))
    (hR : 0 < R) (hd : 0 < d) (hd' : 4 * budget c δ T ≤ d)
    (my : Seen 𝒢 Y T) (h : Error P X Y S T d R)
    (k : Fin n) (ht : t ∈ Icc 0 T) :
    ∃ F, Measurable[𝒢 t.toNNReal] F ∧
      Bound P ((S t).indicator (fun ω => X t ω k - F ω)) (R * (3/4) * Real.exp (d*t)) := by
  let M := Mesh.uniform t
  let W := replaceOn S X Y
  let initial (ω : Ω) := X 0 ω k
  let Z (N : ℕ) := (S t).indicator (fun ω => step δ W B k M N ω + initial ω)
  let F (N : ℕ) (ω : Ω) := step δ Y B k M N ω + initial ω
  let A := (S t).indicator (fun ω => X t ω k)
  have hy : Seen ℱ Y T := fun s hs => (my s hs).mono (hg _) le_rfl
  have hw : Seen ℱ W T := g.seen (p.seenOn T) hy
  have hs := ℱ.le _ _ (g.meas t ht.1)
  have mz (N) : Measurable (Z N) :=
    (((step_meas hw (fun i j _ => p.brownian.adapted i j) δ ht k M N).mono (ℱ.le _) le_rfl).add
      ((measurable_pi_apply k).comp (p.initial_meas.mono (ℱ.le _) le_rfl))).indicator hs
  have ma : Measurable A :=
    ((measurable_pi_apply k).comp ((p.seen t ht.1).mono (ℱ.le _) le_rfl)).indicator hs
  have hz : TendstoInMeasure P Z atTop A := by
    have H : TendstoInMeasure P (fun _ : ℕ => (S t).indicator initial) atTop
        ((S t).indicator initial) := by
      simp [tendstoInMeasure_iff_measureReal_norm];intro ε he;simp [he.not_ge]
    refine (Driver.add (g.limit p Y ht.1 k M) H).congr' (.of_forall fun N => ?_) ?_
    · filter_upwards with ω
      by_cases hw : ω ∈ S t <;> simp [Z,W,hw]
    filter_upwards with ω
    by_cases hw : ω ∈ S t <;> simp [A,initial,hw]
  have E (N) : Bound P (fun ω => Z N ω - (S t).indicator (F N) ω)
      (R * Real.exp (d*t) / 2) := by
    have e : (fun ω => Z N ω - (S t).indicator (F N) ω) =
        (S t).indicator (fun ω => step δ W B k M N ω - step δ Y B k M N ω) := by
      funext ω;by_cases hw : ω ∈ S t <;> simp [Z,F,hw]
    rw [e]
    exact local_step p g hδ hR.le hd hd' hy h k ht M N
  have hA (ω) : |A ω| ≤ 1 := by
    by_cases hw : ω ∈ S t
    · simpa [A,hw,abs_of_nonneg (p.box t ht.1 ω k).1] using (p.box t ht.1 ω k).2
    simp [A,hw]
  obtain ⟨N,hN⟩ := Strong.approximate zero_le_one hA ma mz hz (by positivity) E
  refine ⟨fun ω => Strong.clip 1 (F N ω),?_,?_⟩
  · have hm : Measurable[𝒢 t.toNNReal] (F N) := (step_meas my hb δ ht k M N).add
      ((measurable_pi_apply k).comp (h0.mono (𝒢.mono bot_le) le_rfl))
    let _ := 𝒢 t.toNNReal
    exact measurable_const.max (measurable_const.min hm)
  have e : (S t).indicator (fun ω => X t ω k - Strong.clip 1 (F N ω)) =
      (fun ω => A ω - Strong.clip 1 ((S t).indicator (F N) ω)) := by
    funext ω
    by_cases hw : ω ∈ S t <;> simp [A,hw,Strong.clip]
  rw [e]
  exact hN.mono (le_of_eq (by ring))

theorem local_version {S : Set Ω} {X : Ω → ℝ} {Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} {m' : MeasurableSpace Ω}
    (hm : ∀ i, Measurable[m'] (Y i)) (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ i, Bound (m := m) P (S.indicator (fun x => X x - Y i x)) (r i)) :
    ∃ Z, Measurable[m'] Z ∧ ∀ᵐ ω ∂P, ω ∈ S → X ω = Z ω := by
  let _ := m
  have H : TendstoInMeasure P (fun i => S.indicator (Y i)) atTop (S.indicator X) := by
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
    change ε ≤ ‖S.indicator (Y i) x - S.indicator X x‖ at hx
    have hw : x ∈ S := by by_contra hn; simp [hn,he.not_ge] at hx
    rw [indicator_of_mem hw,indicator_of_mem hw] at hx
    rw [norm_sub_rev,Real.norm_eq_abs] at hx
    change ε^2 ≤ (S.indicator (fun x => X x - Y i x) x)^2
    rw [indicator_of_mem hw]
    rw [← sq_abs (X x - Y i x)]
    exact pow_le_pow_left₀ he.le hx 2
  obtain ⟨k,_,hk⟩ := H.exists_seq_tendsto_ae
  refine ⟨fun x => limsup (fun i => Y (k i) x) atTop,?_,?_⟩
  · let _ := m'
    exact Measurable.limsup (f := fun i => Y (k i)) fun i => hm (k i)
  filter_upwards [hk] with ω hw hω
  simpa only [indicator_of_mem hω] using hw.limsup_eq.symm
end FlagAreas.StrongRadial
