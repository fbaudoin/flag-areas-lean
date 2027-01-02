module

public import FlagAreas.SimplexJacobi.Semigroup

/-! Joint continuity of the finite kernels and projections, including shape dependence. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}



variable {E : Type*} [TopologicalSpace E] {U : E → Shape (n+1)}
  {X Y : E → Coord (n+1)}

theorem rising_cont (k : ℕ) {f : E → ℝ} (hf : Continuous f) :
    Continuous (fun z => rising (f z) k) := by
  induction k generalizing f with
  | zero => exact continuous_const
  | succ k ih => exact hf.mul (ih (hf.add continuous_const))

theorem sum_cont (hu : Continuous U) : Continuous (fun z => sum (U z)) := by
  unfold sum
  fun_prop

theorem size_cont (hu : Continuous U) : Continuous (fun z => size (U z)) := by
  refine ((sum_cont hu).add continuous_const).add (continuous_finsetSum _ fun i _ => ?_)
  exact Continuous.inv₀ (by fun_prop) (fun z => (U z i).property.ne')

theorem mass_cont (hu : Continuous U) (k : Index (n+1)) :
    Continuous (fun z => mass (U z) k) := by
  unfold mass
  exact (continuous_finsetProd _ fun _ _ => rising_cont _ (by fun_prop)).div
    (rising_cont _ (sum_cont hu)) (fun z => (rising_pos (sum_pos (U z)) _).ne')

theorem kernel_continuous (hu : Continuous U) (hx : Continuous X)
    (hy : Continuous Y) (d : ℕ) : Continuous (fun z => kernel (U z) d (X z) (Y z)) :=
  draw_continuous d 0 hx (fun l z => power l (Y z) / mass (U z) l)
    fun l => Continuous.div (by unfold power;fun_prop) (mass_cont hu l) fun z => (mass_pos _ _).ne'

theorem factor_cont (hu : Continuous U) (d i : ℕ) :
    Continuous (fun z => factor (sum (U z)) d i) := by
  unfold Spectral.factor
  refine continuous_finsetProd _ fun j _ => Continuous.div continuous_const
    ((continuous_const.add (sum_cont hu)).add continuous_const) ?_
  intro z
  have hh := sum_pos (U z)
  positivity

theorem block_eq (u : Shape (n+1)) (hx : Simplex x) (hy : Simplex y) (i : ℕ) :
    block u x y i = (kernel u i x y -
      ∑ j ∈ Finset.range i, factor (sum u) i j * block u x y j) / factor (sum u) i i := by
  have h : factor (sum u) i i ≠ 0 := by
    intro he
    have H := factor_lower u i
    rw [he,mul_zero] at H
    linarith
  rw [eq_div_iff h,← blocks u hx hy i,Finset.sum_range_succ,add_sub_cancel_left,mul_comm]

theorem block_cont (hu : Continuous U) (hx : Continuous X) (hy : Continuous Y)
    (sx : ∀ z, Simplex (X z)) (sy : ∀ z, Simplex (Y z)) (i : ℕ) :
    Continuous (fun z => block (U z) (X z) (Y z) i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    simp_rw [fun z => block_eq (U z) (sx z) (sy z) i]
    refine ((kernel_continuous hu hx hy i).sub (continuous_finsetSum _ fun j hj =>
      (factor_cont hu i j).mul (ih j (Finset.mem_range.mp hj)))).div (factor_cont hu i i) ?_
    intro z he
    have H := factor_lower (U z) i
    rw [he,mul_zero] at H
    linarith


theorem transition_cont {T : E → ℝ} (hu : Continuous U) (hx : Continuous X) (hy : Continuous Y)
    (ht : Continuous T) (sx : ∀ z, Simplex (X z)) (sy : ∀ z, Simplex (Y z))
    (st : ∀ z, 0 < T z) :
    Continuous (fun z => transition (U z) (X z) (Y z) (T z)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  let A := size (U z) + 1
  let B := speed (U z) * T z / 32
  have ha : 0 ≤ A := by unfold A;linarith [size_one (U z)]
  have hp := speed_pos (U z)
  have ht' := st z
  have hb : 0 < B := by unfold B; positivity
  have H : Summable (fun i : ℕ => majorant A B (4*i)) :=
    (majorant_summable ha hb).comp_injective (i := fun i : ℕ => 4*i)
      (by intro i j h;dsimp at h;omega)
  refine tendsto_tsum_of_dominated_convergence
    (f := fun w i => term (U w) (X w) (Y w) i (T w)) H ?_ ?_
  · intro i
    have hc : Continuous (fun w => term (U w) (X w) (Y w) i (T w)) := by
      refine (block_cont hu hx hy sx sy i).mul ?_
      unfold loss
      have := sum_cont hu
      fun_prop
    exact hc.tendsto z
  · have hc : Continuous (fun w => speed (U w) * T w / 16) :=
      (((sum_cont hu).min continuous_const).mul ht).div_const _
    have hl : B < speed (U z) * T z / 16 := by unfold B; nlinarith
    filter_upwards [((size_cont hu).tendsto z).eventually
        (ge_mem_nhds (show size (U z) < A by unfold A;linarith)),
      (hc.tendsto z).eventually (le_mem_nhds hl)] with w hw hw' i
    apply (term_bound (U w) (sx w) (sy w) (st w) le_rfl i).trans
    unfold bound majorant
    apply mul_le_mul _ _ (Real.exp_pos _).le (growth_nonneg ha _)
    · unfold growth
      have := size_one (U w)
      exact pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) (4*i)]) (by gcongr) _
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hw' _) (sq_nonneg _))

end FlagAreas.SimplexJacobi
