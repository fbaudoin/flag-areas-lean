module

public import FlagAreas.Spectral.Expansion

/-! Continuity in the parameters, both endpoints and positive time. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet

@[expose] public noncomputable section

namespace FlagAreas.Spectral

variable {n : ℕ} {u x y : Coord n} {a t : ℝ} {d i : ℕ}

variable {E : Type*} [TopologicalSpace E] {U X Y : E → Coord n}

theorem gamma_cont {f : E → ℝ} (h : Continuous f) (hp : ∀ z, 0 < f z) :
    Continuous (fun z => Real.Gamma (f z)) := by
  refine continuous_iff_continuousAt.mpr fun z =>
    (Real.differentiableAt_Gamma (s := f z) ?_).continuousAt.comp h.continuousAt
  exact fun m => ne_of_gt ((neg_nonpos.mpr (Nat.cast_nonneg m)).trans_lt (hp z))

theorem normConst_cont (hn : 0 < n) (hu : Continuous U) (hp : ∀ z j, 0 ≤ U z j) :
    Continuous (fun z => normConst (U z)) := by
  unfold normConst
  refine Continuous.div (continuous_finsetProd _ fun j _ => gamma_cont (by fun_prop)
    (fun z => add_pos_of_pos_of_nonneg zero_lt_one (hp z j)))
    (gamma_cont (by unfold total;fun_prop) (fun z => total_pos hn (hp z))) ?_
  exact fun z => (Real.Gamma_pos_of_pos (total_pos hn (hp z))).ne'

theorem params_cont (hu : Continuous U) : Continuous (fun z => params (U z)) := by
  unfold params
  fun_prop

theorem total_cont (hu : Continuous U) : Continuous (fun z => total (params (U z))) := by
  unfold total params
  fun_prop

theorem base_cont (hn : 0 < n) (hu : Continuous U) :
    Continuous (fun z => normConst (params (U z))) :=
  normConst_cont hn (params_cont hu) (fun _ _ => abs_nonneg _)

theorem mass_cont (hn : 0 < n) (hu : Continuous U) (k : Index n) :
    Continuous (fun z => mass (U z) k) := by
  unfold mass
  refine Continuous.div (normConst_cont hn ?_ ?_) (base_cont hn hu) (fun z => (base_pos _ hn).ne')
  · unfold shifted
    fun_prop
  · intro z j
    unfold shifted
    positivity

theorem kernel_continuous (hn : 0 < n) (hu : Continuous U) (hx : Continuous X)
    (hy : Continuous Y) (d : ℕ) : Continuous (fun z => kernel (U z) d (X z) (Y z)) :=
  draw_continuous d 0 hx (fun l z => power l (Y z) / mass (U z) l)
    fun l => Continuous.div (by unfold power;fun_prop) (mass_cont hn hu l)
      fun z => (mass_pos _ _ hn).ne'

theorem factor_cont (hn : 0 < n) (hu : Continuous U) (d i : ℕ) :
    Continuous (fun z => factor (total (params (U z))) d i) := by
  unfold factor
  refine continuous_finsetProd _ fun j _ => Continuous.div continuous_const
    ((continuous_const.add (total_cont hu)).add continuous_const) ?_
  intro z
  have hh : 0 < total (params (U z)) := zero_lt_one.trans_le (one_le_total _ hn)
  positivity

theorem block_cont (hn : 0 < n) (hu : Continuous U) (hx : Continuous X)
    (hy : Continuous Y) (i : ℕ) : Continuous (fun z => block (U z) (X z) (Y z) i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    simp_rw [block_eq _ _ _ i]
    exact ((kernel_continuous hn hu hx hy i).sub (continuous_finsetSum _ fun j hj =>
      (factor_cont hn hu i j).mul (ih j (Finset.mem_range.mp hj)))).div
        (factor_cont hn hu i i) fun z => (factor_pos (one_le_total _ hn) le_rfl).ne'

theorem term_cont {T : E → ℝ} (hn : 0 < n) (hu : Continuous U) (hx : Continuous X)
    (hy : Continuous Y) (ht : Continuous T) (i : ℕ) :
    Continuous (fun z => term (U z) (X z) (Y z) i (T z)) := by
  refine (block_cont hn hu hx hy i).mul ?_
  simp_rw [loss_eq]
  have := total_cont hu
  unfold eigen
  fun_prop

theorem transition_limit {α : Type*} {l : Filter α} {U X Y : α → Coord n} {T : α → ℝ}
    (hn : 0 < n) (hu : Tendsto U l (𝓝 u)) (hx : Tendsto X l (𝓝 x))
    (hy : Tendsto Y l (𝓝 y)) (ht : Tendsto T l (𝓝 t)) (ht' : 0 < t)
    (sx : ∀ᶠ z in l, Simplex (X z)) (sy : ∀ᶠ z in l, Simplex (Y z)) :
    Tendsto (fun z => transition (U z) (X z) (Y z) (T z)) l (𝓝 (transition u x y t)) := by
  let A := total (params u) + 1
  let B := min (t/2) 1
  have ha : 0 ≤ A := add_nonneg (params_total u) zero_le_one
  have hb : 0 < B := lt_min (by positivity) zero_lt_one
  have hb' : B < t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine tendsto_tsum_of_dominated_convergence
    (f := fun z i => term (U z) (X z) (Y z) i (T z)) (summable_bound ha hb) ?_ ?_
  · intro i
    have H := term_cont (E := Coord n × Coord n × Coord n × ℝ) hn
      (U := Prod.fst) continuous_fst (X := fun z => z.2.1) (by fun_prop)
      (Y := fun z => z.2.2.1) (by fun_prop) (T := fun z => z.2.2.2) (by fun_prop) i
    exact (H.tendsto (u,x,y,t)).comp (hu.prodMk_nhds (hx.prodMk_nhds (hy.prodMk_nhds ht)))
  · have H := ((total_cont (continuous_id (X := Coord n))).tendsto u).comp hu
    filter_upwards [sx,sy,ht.eventually (le_mem_nhds hb'),
      H.eventually (ge_mem_nhds (show total (params u) < A by unfold A;linarith))] with z h k b c
    exact term_bound hn h k c hb (min_le_right _ _) b

theorem loss_strict (u : Coord n) (hn : 0 < n) : StrictMono (loss u) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [loss_total,loss_total]
  push_cast
  linarith [one_le_total u hn, Nat.cast_nonneg (α := ℝ) i]

/-- Uniform approach to the stationary Dirichlet density, at the first positive rate. -/
theorem equilibration (u : Coord n) (hn : 0 < n) (hx : Simplex x) (hy : Simplex y)
    (ht : 1 ≤ t) :
    |transition u x y t - 1| ≤
      (∑' i : ℕ, bound (total (params u)) 1 (i+1)) * Real.exp (-loss u 1 * (t-1)) := by
  have hs := term_summable u hn hx hy (zero_lt_one.trans_le ht)
  have h : term u x y 0 t = 1 := by simp [term,block_zero u x y hn,loss]
  rw [transition,hs.tsum_eq_zero_add,h,add_sub_cancel_left,← Real.norm_eq_abs,← tsum_mul_right]
  have hi : Function.Injective (fun i : ℕ => i+1) := Nat.succ_injective
  have hb := (summable_bound (params_total u) zero_lt_one).comp_injective hi
  have ht' := (hs.comp_injective hi).norm
  refine (norm_tsum_le_tsum_norm ht').trans (Summable.tsum_le_tsum ?_ ht' (hb.mul_right _))
  intro i
  change ‖term u x y (i+1) t‖ ≤ bound _ 1 (i+1) * _
  have he : term u x y (i+1) t =
      term u x y (i+1) 1 * Real.exp (-loss u (i+1) * (t-1)) := by
    rw [term,term,mul_assoc,← Real.exp_add]
    ring_nf
  rw [he,norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul (term_bound hn hx hy le_rfl zero_lt_one le_rfl le_rfl _) _
    (Real.exp_pos _).le (majorant_nonneg (params_total _) _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg ((loss_strict u hn).monotone (by omega))) (sub_nonneg.mpr ht))

end FlagAreas.Spectral
