module

public import FlagAreas.Lamperti.Fourier

/-! Recovering the history of the time-changed process at a fixed angular time. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Clock
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Lamperti

open FlagAreas.Euclidean
open scoped ComplexConjugate

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}
    {r t s a : ℝ} {z : Row n} {G : Ω → Pinned.Path n}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Row n} {U : Set Ω} {V : Set Γ}
    {L : Form n} {i j : ℕ}

variable {u v : ℝ}

def probe (B : ℝ≥0 → Γ → ℝ) (r : ℝ) (X : ℝ → Ω → Row n) (u v : ℝ) (N j : ℕ)
    (w : Ω × Γ) : Row n :=
  let d := roundUp u N (τ n B r v w.2) j
  radius B r (speed n) d w.2 • X d w.1

omit [IsProbabilityMeasure Q] in
theorem probe_meas (hn : 2 ≤ n) (p : Round P ℱ X G z) (h : Driver Q B)
    (r v : ℝ) (hu : 0 ≤ u) {N j : ℕ} (hj : j ≤ N) :
    Measurable[joint ℱ h.obs u.toNNReal] (probe B r X u v N j) := by
  have hm (s : ℝ) (hs : s ∈ Icc 0 u) :
      Measurable[joint ℱ h.obs u.toNNReal]
        (fun w : Ω × Γ => radius B r (speed n) s w.2 • X s w.1) := by
    have hl := Real.toNNReal_mono hs.2
    have hx := (p.diffusion.observed s hs.1).mono (ℱ.mono hl) le_rfl
    have hb := (past_obs B s.toNNReal).mono (past_mono B hl) le_rfl
    let _ := ℱ u.toNNReal
    let _ := past B u.toNNReal
    have hr : Measurable (radius B r (speed n) s) :=
      continuous_exp.measurable.comp ((measurable_const.add hb).add measurable_const)
    exact (hr.comp measurable_snd).smul (hx.comp measurable_fst)
  induction j with
  | zero => exact hm 0 ⟨le_rfl,hu⟩
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    have he := h.stopping r (speed_pos hn) (le_max_right v 0) (grid u N j)
    have he' : MeasurableSet[past B u.toNNReal] {y | grid u N j < τ n B r v y} := by
      have hh := past_mono B (Real.toNNReal_mono (grid_mem hu hj').2) _ he
      let _ := past B u.toNNReal
      simpa only [compl_ofPred,not_le,τ] using hh.compl
    let _ := ℱ u.toNNReal
    let _ := past B u.toNNReal
    have H : Measurable (fun w : Ω × Γ => if grid u N j < τ n B r v w.2 then
        radius B r (speed n) (grid u N (j+1)) w.2 • X (grid u N (j+1)) w.1 else probe B r X u v N j w) :=
      Measurable.ite (measurable_snd he') (hm _ (grid_mem hu hj)) (ih hj')
    convert H using 1 <;> try rfl
    funext w
    simp only [probe,roundUp]
    split <;> rfl

def observed (B : ℝ≥0 → Γ → ℝ) (r : ℝ) (X : ℝ → Ω → Row n) (u v : ℝ)
    (w : Ω × Γ) (i : Fin n) : ℂ :=
  ⟨limsup (fun N => (probe B r X u v N N w i).re) atTop,
   limsup (fun N => (probe B r X u v N N w i).im) atTop⟩

omit [IsProbabilityMeasure Q] in
theorem observed_meas (hn : 2 ≤ n) (p : Round P ℱ X G z) (h : Driver Q B)
    (r v : ℝ) (hu : 0 ≤ u) :
    Measurable[joint ℱ h.obs u.toNNReal] (observed B r X u v) := by
  have hm := fun N => probe_meas hn p h r v hu (le_refl N)
  let _ := joint ℱ h.obs u.toNNReal
  refine Measurable.of_eval fun i => ?_
  have hi := fun N => (measurable_pi_apply i).comp (hm N)
  have he : Continuous (fun p : ℝ × ℝ => (⟨p.1,p.2⟩ : ℂ)) := by
    have he : (fun p : ℝ × ℝ => (⟨p.1,p.2⟩ : ℂ)) = fun p => (p.1:ℂ) + ↑p.2 * Complex.I := by
      funext p;apply Complex.ext <;> simp
    rw [he];fun_prop
  exact he.measurable.comp ((Measurable.limsup (fun N => Complex.continuous_re.measurable.comp (hi N))).prodMk
    (Measurable.limsup (fun N => Complex.continuous_im.measurable.comp (hi N))))

omit m [IsProbabilityMeasure Q] in
theorem observed_eq (hn : 2 ≤ n) (h : Driver Q B) (r : ℝ) (hu : 0 ≤ u)
    {w : Ω × Γ} (hw : ∀ s, 0 ≤ s → G w.1 s = (X s w.1,wind X s w.1))
    (hv : τ n B r v w.2 ≤ u) : observed B r X u v w = process B r G v w := by
  have ht := (h.regular (speed_pos hn) r w.2).nonneg (le_max_right v 0)
  have he := round_limit hu (show 0 ≤ τ n B r v w.2 from ht)
  rw [min_eq_right hv] at he
  have H : Tendsto (fun N => probe B r X u v N N w) atTop (𝓝 (process B r G v w)) := by
    refine ((point_cont h r G w).continuousAt.tendsto.comp he).congr' ?_
    filter_upwards with N
    simp only [Function.comp_apply,point,hw _ (round_mem hu (show 0 ≤ τ n B r v w.2 from ht) N).1,probe]
  funext i
  have hi := tendsto_pi_nhds.mp H i
  exact Complex.ext ((Complex.continuous_re.tendsto _ |>.comp hi).limsup_eq)
    ((Complex.continuous_im.tendsto _ |>.comp hi).limsup_eq)

def history (Z : ℝ → Ω → Row n) (s : ℝ) (w : Ω) (v : Icc 0 s) := Z v w

abbrev known (Z : ℝ → Ω → Row n) (s : ℝ) :=
  MeasurableSpace.comap (history Z s) inferInstance

theorem known_le (hm : ∀ t, Measurable (X t)) (s : ℝ) : known X s ≤ m :=
  (show Measurable (history X s) from Measurable.of_eval fun v => hm v).comap_le

omit m [IsProbabilityMeasure Q] in
theorem tau_mono (hn : 2 ≤ n) (h : Driver Q B) (r : ℝ) (y : Γ) (hst : s ≤ t) :
    τ n B r s y ≤ τ n B r t y := by
  unfold τ
  rcases (max_le_max_right 0 hst).eq_or_lt with he|hl
  · rw [he]
  exact ((h.regular (speed_pos hn) r y).increasing (le_max_right s 0) hl).le

omit [IsProbabilityMeasure Q] in
theorem active (hn : 2 ≤ n) (p : Round P ℱ X G z) (h : Driver Q B)
    (r t : ℝ) {A : Set (Ω × Γ)} (ha : MeasurableSet[known (process B r G) s] A) :
    Active (P.prod Q) (joint ℱ h.obs) A (fun w => τ n B r s w.2)
      (fun w => τ n B r t w.2) := by
  rintro u hu
  obtain ⟨E,hE,rfl⟩ := ha
  let F (w : Ω × Γ) (v : Icc 0 s) := observed B r X u v w
  have hm : Measurable[joint ℱ h.obs u.toNNReal] F := by
    let _ := joint ℱ h.obs u.toNNReal
    exact Measurable.of_eval fun v => observed_meas hn p h r v hu
  have he (v : ℝ) : MeasurableSet[joint ℱ h.obs u.toNNReal]
      {w : Ω × Γ | τ n B r v w.2 ≤ u} := by
    have H := h.stopping r (speed_pos hn) (le_max_right v 0) u
    let _ := ℱ u.toNNReal
    let _ := past B u.toNNReal
    exact measurable_snd H
  refine ⟨(F ⁻¹' E) ∩ ({w | τ n B r s w.2 ≤ u} ∩ {w | τ n B r t w.2 ≤ u}ᶜ),
    (hm hE).inter ((he s).inter (he t).compl),?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae p.paths] with w hw
  simp only [mem_inter_iff,mem_preimage,mem_compl_iff,mem_ofPred_eq,not_le]
  by_cases hs : τ n B r s w.2 ≤ u
  · have eq : F w = history (process B r G) s w := by
      funext v
      exact observed_eq hn h r hu hw.2 ((tau_mono hn h r _ v.2.2).trans hs)
    rw [eq]
  simp [hs]

end FlagAreas.Lamperti
