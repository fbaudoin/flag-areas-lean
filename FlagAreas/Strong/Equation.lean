module

public import FlagAreas.Strong.Realize

/-! Transfer the Itô equation through deterministic finite sums. -/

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

open scoped FlagAreas.Normal

variable {Γ : Type*} [m' : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 m'} {Y : Noise n Γ} {W : Γ → Frame n}
    {f : ℝ → Input n → Frame n}


open Construction.Dyadic (sample_bounds)


def coordinate (n : ℕ) : Noise n (Input n) := fun i j s z => z.2 s.toNNReal (i,j)

theorem coordinate_meas (i j : Fin n) (s : ℝ) :
    Measurable (coordinate n i j s) :=
  (measurable_pi_apply (i,j)).comp ((measurable_pi_apply s.toNNReal).comp measurable_snd)

omit m in
theorem eval_coordinate (W : Ω → Frame n) (B : Noise n Ω)
    (i j : Fin n) (hs : 0 ≤ s) (x : Ω) :
    coordinate n i j s (input W B x) = B i j s x := by
  simp only [coordinate,input,Real.coe_toNNReal _ hs]

theorem update_meas (hf : ∀ s, Measurable (f s)) (L : Probe n) (ht : 0 ≤ t)
    (M : Mesh t) (N : ℕ) :
    Measurable (update (obs (run f)) (coordinate n) a L M N) := by
  let G : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Input n)) :=
    ⟨fun _ => inferInstance,fun _ _ _ => le_rfl,fun _ => le_rfl⟩
  have H : Seen G (obs (run f)) t := fun L s _ =>
    (L.continuous.comp continuous_subtypeVal).measurable.comp (run_meas hf s)
  exact H.update_meas (fun i j s _ => coordinate_meas i j s) ⟨ht,le_rfl⟩ L M N

omit m in
theorem eval_update {x : Ω} {W : Ω → Frame n}
    (h : ∀ s, 0 ≤ s → U s x = motion f W B s x)
    (L : Probe n) (ht : 0 ≤ t) (M : Mesh t) (N : ℕ) :
    update (obs U) B a L M N x =
      update (obs (run f)) (coordinate n) a L M N (input W B x) := by
  unfold update
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    dsimp only [obs]
    rw [eval_coordinate _ _ _ _ (M.nonneg ht N _),eval_coordinate _ _ _ _ (M.nonneg ht N _),
      h _ (M.nonneg ht N _)]
    rfl
  · refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [obs]
    rw [h _ (M.nonneg ht N _)]
    rfl

theorem equation (p : ContinuousFrame P ℱ U) (b : Brownian P ℱ B c)
    (hf : ∀ s, Measurable (f s)) (e : Reads P U B f) (u : Ito P U B a)
    (hw : Measurable[𝒢 0] W) (y : Brownian Q 𝒢 Y c) (h : Matching P U B Q W Y) :
    Ito Q (motion f W Y) Y a := by
  intro L t ht M
  let F := update (obs (run f)) (coordinate n) a L M
  let G := fun z => L (run f t z) - L (run f 0 z)
  have hc : Measurable (fun A : Frame n => L A) := (L.continuous.comp continuous_subtypeVal).measurable
  have hg : Measurable G := (hc.comp (run_meas hf _)).sub (hc.comp (run_meas hf _))
  have H : TendstoInMeasure P (fun i => F i ∘ input (U 0) B) atTop (G ∘ input (U 0) B) := by
    refine TendstoInMeasure.congr (fun i => ?_) ?_ (updates p u L ht M)
    · exact (e.eq p).mono fun _ hx => eval_update hx L ht M i
    · filter_upwards [e.eq p] with x hx
      dsimp only [obs,Function.comp_apply]
      rw [hx t ht,hx 0 le_rfl]
      rfl
  have K := transfer (input_meas (start_meas p) b) (input_meas hw y) h
    (update_meas hf L ht M) hg H
  have q := continuous p b hf e hw y h
  have D := drift_limit q (g := fun W => -a * L W)
    (continuous_const.mul (L.continuous.comp continuous_subtypeVal)) ht M
  refine TendstoInMeasure.congr (fun i => ae_of_all _ fun x => ?_) (EventuallyEq.rfl)
    (Driver.sub K D)
  rw [Function.comp_apply,← eval_update (U := motion f W Y) (fun _ _ => rfl) L ht M i]
  unfold update
  have E : left (fun s => -a * L (shifted (motion f W Y) 0 x s)) M i =
      left (fun s => obs (motion f W Y) ((-a) • L) s x) M i := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    rw [shift_eval le_rfl (M.nonneg ht i k),add_zero]
    rfl
  rw [E,add_sub_cancel_right]
  rfl


theorem recovery_meas (hf : ∀ s, Measurable (f s)) (i j : Fin n) (M : Mesh t) (N : ℕ) :
    Measurable (meshSum (view (increment (direction i j))) (run f) M N) := by
    unfold meshSum
    apply Finset.measurable_fun_sum
    intro k _
    have mc : Measurable (Function.uncurry (view (increment (direction i j)))) :=
      (Driver.view_cont (increment_smooth (direction i j))).measurable
    have hh := mc.comp ((run_meas hf (M.time N k)).prodMk (run_meas hf (M.time N (k+1))))
    dsimp only [Function.comp_def,Function.uncurry] at hh
    dsimp only [increments]
    exact hh

theorem recovery (p : ContinuousFrame P ℱ U) (b : Brownian P ℱ B c)
    (hf : ∀ s, Measurable (f s)) (e : Reads P U B f) (u : Developed P ℱ U B)
    (hw : Measurable[𝒢 0] W) (y : Brownian Q 𝒢 Y c) (h : Matching P U B Q W Y) :
    Developed Q 𝒢 (motion f W Y) Y := by
  intro i j
  refine ⟨y.adapted i j,?_⟩
  intro t ht M
  let F := meshSum (view (increment (direction i j))) (run f) M
  have H := recovery_meas hf i j M
  have E : TendstoInMeasure P (fun N => F N ∘ input (U 0) B) atTop
      (coordinate n i j t ∘ input (U 0) B) := by
    refine TendstoInMeasure.congr (fun N => ?_) (ae_of_all _ fun x =>
      (eval_coordinate (U 0) B i j ht x).symm) ((u i j).2 t ht M)
    filter_upwards [e.eq p] with x hx
    dsimp only [F,Function.comp_apply,meshSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold increments
    rw [hx _ (M.nonneg ht N _),hx _ (M.nonneg ht N _)]
    rfl
  have R := transfer (input_meas (start_meas p) b) (input_meas hw y) h H (coordinate_meas i j t) E
  have R' := TendstoInMeasure.congr_right (g' := Y i j t) (ae_of_all _ fun x => eval_coordinate W Y i j ht x) R
  exact R'

theorem realize (p : Solution P ℱ U B c a) (hf : ∀ s, Measurable (f s)) (e : Reads P U B f)
    (hw : Measurable[𝒢 0] W) (y : Brownian Q 𝒢 Y c) (h : Matching P U B Q W Y) :
    Solution Q 𝒢 (motion f W Y) Y c a ∧ motion f W Y 0 =ᵐ[Q] W :=
  ⟨⟨continuous p.continuous p.drivers hf e hw y h,y,
    recovery p.continuous p.drivers hf e p.recover hw y h,
    equation p.continuous p.drivers hf e p.equation hw y h⟩,
    starts p.continuous p.drivers hf e hw y h⟩

end FlagAreas.Strong
