module

public import FlagAreas.Simplex.Approximation

/-! Symmetric positive kernels for the Dirichlet reference law. -/

open Filter Topology MeasureTheory Set Real
open FlagAreas.Endpoint

@[expose] public noncomputable section

namespace FlagAreas.Dirichlet

variable {n : ℕ}

variable (u x y : Coord n) (d : ℕ) (k : Index n)

def kernel (u : Coord n) (d : ℕ) (x y : Coord n) : ℝ :=
  draw x d 0 (fun l => power l y / mass u l)

theorem draw_power (f : Index n → ℝ) :
    draw x d k (fun l => power l y * f l) = power k y * draw (x*y) d k f := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    rw [draw,draw,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ih,power_raise,Pi.mul_apply]; ring

theorem kernel_symm : kernel u d x y = kernel u d y x := by
  simp only [kernel,div_eq_mul_inv,draw_power]
  rw [mul_comm x y]
  simp [power]

theorem draw_continuous {E : Type*} [TopologicalSpace E] {X : E → Coord n}
    (hX : Continuous X) (F : Index n → E → ℝ) (hf : ∀ l, Continuous (F l)) :
    Continuous (fun z => draw (X z) d k (fun l => F l z)) := by
  induction d generalizing k with
  | zero => exact hf k
  | succ d ih =>
    simp only [draw]
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hX).mul (ih _)

@[fun_prop] theorem kernel_cont :
    Continuous (fun z : Coord n × Coord n => kernel u d z.1 z.2) :=
  draw_continuous d 0 continuous_fst (fun l z => power l z.2 / mass u l)
    (fun l => by unfold power; fun_prop)

theorem kernel_nonneg (hn : 0 < n) (hx : Simplex x) (hy : Simplex y) :
    0 ≤ kernel u d x y :=
  (draw_zero x d 0).ge.trans (draw_mono x d 0 _ _ hx fun l _ =>
    div_nonneg (power_bound y l hy).1 (mass_pos u l hn).le)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem integral_draw (F : Index n → Ω → ℝ) (hf : ∀ l, Integrable (F l) P) :
    Integrable (fun z => draw x d k (fun l => F l z)) P ∧
    (∫ z, draw x d k (fun l => F l z) ∂P) = draw x d k (fun l => ∫ z, F l z ∂P) := by
  induction d generalizing k with
  | zero => exact ⟨hf k,rfl⟩
  | succ d ih =>
    simp only [draw]
    refine ⟨integrable_finsetSum _ (fun i _ => (ih _).1.const_mul (x i)),?_⟩
    rw [integral_finsetSum _ (fun i _ => (ih _).1.const_mul (x i))]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,(ih _).2]

theorem Reference.kernel_test {μ : Measure (Coord n)} (h : Reference μ) (hn : 0 < n) :
    (∫ y, kernel u d x y * power k y ∂law u μ) = average u x k 0 d := by
  let F (l : Index n) (z : Coord n) := power (l+k) z / mass u l
  have hi (l : Index n) : Integrable (F l) (law u μ) :=
    (Integrable.of_integral_ne_zero ((h.moment u (l+k) hn).trans_ne
      (mass_pos u _ hn).ne')).div_const _
  have he (z : Coord n) : kernel u d x z * power k z = draw x d 0 (fun l => F l z) := by
    rw [kernel,mul_comm,← draw_scale]
    apply draw_congr
    intro l _
    unfold F; rw [power_add]
    ring
  simp_rw [he]
  rw [(integral_draw x d 0 F hi).2]
  apply draw_congr
  intro l _
  unfold F
  rw [integral_div,h.moment u _ hn,ratio]

theorem Reference.kernel_mass {μ : Measure (Coord n)} (h : Reference μ) (hn : 0 < n)
    (hx : Simplex x) : (∫ y, kernel u d x y ∂law u μ) = 1 := by
  have he : ratio u 0 = fun _ => 1 := by
    funext l; rw [ratio,add_zero,div_self (mass_pos u l hn).ne']
  simpa [power,average,he,draw_const _ _ _ hx] using h.kernel_test u x d 0 hn


theorem compact_simplex : IsCompact {y : Coord n | Simplex y} := by
  have he : {y : Coord n | Simplex y} =
      Icc (0 : Coord n) 1 ∩ {y : Coord n | ∑ j, y j = 1} := by
    ext y
    simp [Simplex,Pi.le_def,forall_and]
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

def smoothLaw (u : Coord n) (Q : Measure (Coord n)) (d : ℕ) (y : Coord n) :=
  ∫ z, kernel u d y z ∂Q

variable {Q μ : Measure (Coord n)} [IsProbabilityMeasure Q]

theorem smooth_test (h : Reference μ) (hn : 0 < n) (hs : ∀ᵐ z ∂Q, Simplex z) :
    (∫ y, smoothLaw u Q d y * power k y ∂law u μ) = ∫ z, average u z k 0 d ∂Q := by
  have := h.probability u hn
  let F (z : Coord n × Coord n) := kernel u d z.1 z.2 * power k z.1
  have hc : Continuous F := (kernel_cont u d).mul (by unfold power; fun_prop)
  have hi : Integrable F ((law u μ).prod Q) := by
    obtain ⟨C,hC⟩ := (compact_simplex.prod compact_simplex).exists_bound_of_continuousOn
      hc.continuousOn
    apply (integrable_const C).mono' hc.measurable.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h.law_inside u),
      Measure.quasiMeasurePreserving_snd.ae hs] with z h₁ h₂
    exact hC z ⟨h₁.simplex,h₂⟩
  have he (y : Coord n) : smoothLaw u Q d y * power k y = ∫ z, F (y,z) ∂Q :=
    (integral_mul_const _ _).symm
  simp_rw [he]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with z
  unfold F
  simp_rw [kernel_symm u _ z d]
  exact h.kernel_test u z d k hn

theorem smooth_limit (h : Reference μ) (hn : 0 < n) (hs : ∀ᵐ z ∂Q, Simplex z) :
    Tendsto (fun m => ∫ y, smoothLaw u Q m y * power k y ∂law u μ)
      atTop (𝓝 (∫ z, power k z ∂Q)) := by
  simp_rw [smooth_test u _ k h hn hs]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro m
    have hc : Continuous (fun z => average u z k 0 m) :=
      draw_continuous m 0 continuous_id (fun l _ => ratio u k l) (fun _ => continuous_const)
    exact hc.measurable.aestronglyMeasurable
  · exact integrable_const _
  · intro m
    filter_upwards [hs] with z hz
    obtain ⟨h₁,h₂⟩ := average_bound u z k 0 m hn hz
    rwa [Real.norm_of_nonneg h₁]
  · exact hs.mono fun z hz => average_limit u z k 0 hn hz


theorem power_int (hs : ∀ᵐ z ∂Q, Simplex z) : Integrable (power k) Q := by
  apply (integrable_const (1:ℝ)).mono' (show Measurable (power k) by unfold power; fun_prop).aestronglyMeasurable
  filter_upwards [hs] with z hz
  rw [Real.norm_of_nonneg (power_bound z k hz).1]
  exact (power_bound z k hz).2

theorem smooth_draw (hs : ∀ᵐ z ∂Q, Simplex z) :
    smoothLaw u Q d y = draw y d 0 (fun l => (∫ z, power l z ∂Q) / mass u l) := by
  have H := (integral_draw y d 0 (fun l z => power l z / mass u l)
    (fun l => (power_int l hs).div_const _)).2
  simpa only [integral_div,smoothLaw,kernel] using H

theorem smooth_cont (hs : ∀ᵐ z ∂Q, Simplex z) : Continuous (smoothLaw u Q d) := by
  rw [show smoothLaw u Q d = fun y => draw y d 0
    (fun l => (∫ z, power l z ∂Q) / mass u l) from funext fun y => smooth_draw u y d hs]
  exact draw_continuous d 0 continuous_id _ (fun _ => continuous_const)

end FlagAreas.Dirichlet
