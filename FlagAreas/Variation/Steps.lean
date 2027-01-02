module

public import FlagAreas.Variation.Pair
public import FlagAreas.Mixture.Horizontal

/-! Exact increments of the masses and lifted phases on sufficiently fine meshes. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Variation

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {M : Mesh T} {r : Fin n} [IsProbabilityMeasure P]


open Polar Rotate

def Steps (P : Measure Ω) (U : ℝ → Ω → Frame n) (M : Mesh T)
    (X : ℝ → Ω → ℝ) (f : Mat n × Mat n → ℝ) :=
  ∀ᵐ x ∂P, ∀ᶠ N in atTop, ∀ l, l < M.size N →
    X (M.time N (l+1)) x - X (M.time N l) x =
      f (U (M.time N l) x,U (M.time N (l+1)) x)

variable (r k : Fin n)

def massStep (z : Mat n × Mat n) : ℝ :=
  if pivotProduct r z.1 = 0 then 0 else change (mass r k) z

theorem mass_local : LocalPair r (massStep r k) := by
  constructor
  · intro z hz
    have H := (pivotProduct_smooth r).continuous.comp
      (continuous_fst (Y := Mat n))
    have hg : ContDiff ℝ 2 (change (mass r k)) :=
      ((mass_smooth r k).comp contDiff_snd).sub ((mass_smooth r k).comp contDiff_fst)
    apply hg.contDiffAt.congr_of_eventuallyEq
    filter_upwards [H.continuousAt.eventually_ne hz] with p hp
    simp [massStep,show pivotProduct r p.1 ≠ 0 from hp]
  · intro z hz; simp [massStep,hz]
  · intro V; simp [massStep,change]

theorem mass_step_jet (hd : Standard D) (V : Frame n) (hv : InChart V r) (i j : Fin n) :
    Jet (fun s => massStep r k (V,flow V (D i j) s)) 0
      (velocity (massField r k) V (D i j)) (acceleration r k D V i j) := by
  simp only [massStep,(pivotProduct_ne r V).mpr hv,↓reduceIte]
  exact mass_jet r k hd V i j

omit [IsProbabilityMeasure P] in
theorem mass_steps (hi : Inside P U r) (ht : 0 ≤ T) (M : Mesh T) :
    Steps P U M (fun s x => massPath (rowPath U r) s x k) (massStep r k) := by
  filter_upwards [hi] with x hx
  exact .of_forall fun N l _ => by
    rw [massStep,ite_eq_right ((pivotProduct_ne r _).mpr (hx _ (M.nonneg ht N l)))]
    rfl

omit [IsProbabilityMeasure P] in
theorem angle_steps (p : ContinuousFrame P ℱ U) (hi : Inside P U r) (ht : 0 ≤ T) (M : Mesh T) :
    Steps P U M (fun s x => wind (rowPath U r) s x k) (argStep r k) := by
  filter_upwards [p.paths,hi] with x hx h'
  let z (s : ℝ) := U s x r k
  have hc : ContinuousOn z (Ici 0) :=
    (eval_smooth r k).continuous.comp_continuousOn (continuous_subtypeVal.comp_continuousOn hx)
  obtain ⟨L,hL,_,he⟩ := log_lift hc (fun t h => h' t h k)
  have hw (s : ℝ) (hs : 0 ≤ s) :
      wind (rowPath U r) s x k = (L s).im - (L 0).im := by
    change increment z (max s 0) = _
    rw [max_eq_left hs,increment_eq hs hL.continuousOn (fun a h => he a h.1)]
  filter_upwards [mesh_kernel 1 r k x M ht (hx.mono Icc_subset_Ici_self) (fun s h => h' s h.1),
    M.small ht hL.continuousOn Real.pi_pos] with N hN h l hl
  have h₁ := M.nonneg ht N l
  have h₂ := M.nonneg ht N (l+1)
  have hd := h l hl _ (right_mem_Icc.mpr (M.step ht N l))
  rw [dist_eq_norm] at hd
  have hm := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hd)
  rw [hw _ h₂,hw _ h₁,arg_eq r k ((pivotProduct_ne r _).mpr (h' _ h₁)) (hN l hl)]
  change _ = (Complex.log (z _ / z _)).im
  rw [← he _ h₂,← he _ h₁,← Complex.exp_sub, Complex.log_exp hm.1 hm.2.le, Complex.sub_im]
  ring


variable {r} {f g : Mat n × Mat n → ℝ} {X Y : ℝ → Ω → ℝ}

theorem steps_limit_of_meas (ht : 0 ≤ T)
    (hc : ∀ N, Measurable (meshSum (view (fun z => f z * g z)) U M N))
    (hx : ∀ s, 0 ≤ s → Measurable (X s)) (hy : ∀ s, 0 ≤ s → Measurable (Y s))
    (hX : Steps P U M X f) (hY : Steps P U M Y g) {Z : Ω → ℝ}
    (h : TendstoInMeasure P (meshSum (view (fun z => f z * g z)) U M) atTop Z) :
    TendstoInMeasure P (Stratonovich.bracket X Y M) atTop Z := by
  let B := Stratonovich.bracket X Y M
  let C := meshSum (view (fun z => f z * g z)) U M
  have hb (N : ℕ) : Measurable (B N) := by
    apply Finset.measurable_fun_sum
    intro l _
    exact ((hx _ (M.nonneg ht N _)).sub (hx _ (M.nonneg ht N _))).mul
      ((hy _ (M.nonneg ht N _)).sub (hy _ (M.nonneg ht N _)))
  have hz : Tendsto (fun N => P.real {x | B N x = C N x}ᶜ) atTop (𝓝 0) := by
    apply rare (fun N => (measurableSet_eq_fun (hb N) (hc N)).compl)
    filter_upwards [hX,hY] with x h₁ h₂
    filter_upwards [h₁,h₂] with N h₁ h₂
    apply not_not.mpr
    change B N x = C N x
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [h₁ l (Finset.mem_range.mp hl),h₂ l (Finset.mem_range.mp hl)]
    rfl
  rw [tendstoInMeasure_iff_measureReal_norm] at h ⊢
  intro ε hε
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun N => ?_)
    (by simpa using hz.add (h ε hε))
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro x hx'
  by_cases he : B N x = C N x
  · right
    change ε ≤ ‖C N x - Z x‖
    rwa [← he]
  exact Or.inl he

theorem steps_limit (p : ContinuousFrame P ℱ U) (ht : 0 ≤ T)
    (hf : LocalPair r f) (hg : LocalPair r g)
    (hx : ∀ s, 0 ≤ s → Measurable (X s)) (hy : ∀ s, 0 ≤ s → Measurable (Y s))
    (hX : Steps P U M X f) (hY : Steps P U M Y g) {Z : Ω → ℝ}
    (h : TendstoInMeasure P (meshSum (view (fun z => f z * g z)) U M) atTop Z) :
    TendstoInMeasure P (Stratonovich.bracket X Y M) atTop Z := by
  have H : LocalPair r (fun z => f z * g z) := ⟨fun z hz =>
    (hf.smooth z hz).mul (hg.smooth z hz),fun z hz => by rw [hf.outside z hz,zero_mul],
    fun V => by rw [hf.diag V,zero_mul]⟩
  exact steps_limit_of_meas ht (fun N => (H.meas p ht M N).mono (ℱ.le _) le_rfl)
    hx hy hX hY h

end FlagAreas.Variation
