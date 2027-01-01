module

public import FlagAreas.Period.Cells

/-! Periodization of integrable densities in turns. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Period

variable {n : ℕ} {x y : Coord n} {b t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def fold (f : Coord n → E) (u : Torus n) := ∑' k : WindingIndex n, f (repr u + grid k)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem shift_int {f : Coord n → E} (hc : Continuous f) (k : WindingIndex n) :
    Integrable (fun u : Torus n => f (repr u + grid k)) := by
  let g (v : Coord n) := f (v + grid k)
  have hg : Continuous g := hc.comp (continuous_id.add continuous_const)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := corner n) (b := corner n + 1)).exists_bound_of_continuousOn
    hg.continuousOn
  apply (integrable_const C).mono' (hg.stronglyMeasurable.comp_measurable (repr_meas n)).aestronglyMeasurable
  filter_upwards with u
  have H := (measurableEquivPiIoc (corner n) u).property
  exact hC (repr u) ⟨fun i => (H i).1.le,fun i => (H i).2⟩

theorem fold_integral {f : Coord n → E} (hc : Continuous f) (hi : Integrable f) :
    ∫ u, fold f u = ∫ v, f v := by
  have H := (unfold_sum hi.norm).summable
  exact (integral_tsum_of_summable_integral_norm
    (F := fun k u => f (repr u + grid k)) (shift_int hc) H).symm.trans (unfold_sum hi).tsum_eq

theorem fold_nonneg {f : Coord n → ℝ} (hf : ∀ v, 0 ≤ f v) (u : Torus n) :
    0 ≤ fold f u := tsum_nonneg fun _ => hf _

theorem fold_int {f : Coord n → ℝ} (hc : Continuous f) (hi : Integrable f)
    (hp : 0 < ∫ v, f v) : Integrable (fold f) :=
  .of_integral_ne_zero ((fold_integral hc hi).trans_ne hp.ne')

theorem fold_test {f : Coord n → ℝ} (hc : Continuous f) (hi : Integrable f)
    (g : C(Torus n, ℂ)) :
    ∫ u, (↑(fold f u) : ℂ) * g u = ∫ v, (f v : ℂ) * g (wrap v) := by
  let F (v : Coord n) := (f v : ℂ) * g (wrap v)
  have h : Continuous F := hc.ofReal.mul (g.continuous.comp (wrap_cont n))
  have hi' : Integrable F :=
    hi.ofReal.mul_bdd (g.continuous.comp (wrap_cont n)).aestronglyMeasurable
      (.of_forall fun _ => g.norm_coe_le_norm _)
  rw [← fold_integral h hi']
  apply integral_congr_ae
  filter_upwards with u
  simp only [fold,F,wrap_add,wrap_grid,add_zero,wrap_repr,Complex.ofReal_tsum,tsum_mul_right]

theorem turns_cont (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (hy : inside y) : Continuous (turns b t x y) :=
  continuous_const.mul ((Inversion.inverse_cont (Bridge.integrable hn hx hy ht hb)).comp
    (show Continuous (radians (n := n)) by unfold radians;fun_prop))

theorem turns_int (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (hy : inside y) : Integrable (turns b t x y) :=
  .of_integral_ne_zero ((turns_mass hn hb ht hx hy).trans_ne
    (transition_pos hn _ hx.simplex hy.simplex ht).ne')

end FlagAreas.Period
