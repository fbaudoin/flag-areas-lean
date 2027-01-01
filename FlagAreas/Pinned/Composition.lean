module

public import FlagAreas.Pinned.Sheets

/-! Composition with the second half reversed, grouped by the difference of indices. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Pinned

open FlagAreas.Period ProbabilityTheory

variable {n : ℕ} {x y v : Coord n} {b t ε : ℝ}

variable {μ : Measure (Coord n)}

def pair (b t : ℝ) (x v y w : Coord n) :=
  turns b t x y w * turns b t y x (v-w)

theorem pair_pos (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hx : inside x)
    (hy : inside y) (v w : Coord n) : 0 ≤ pair b t x v y w :=
  mul_nonneg (turns_nonneg hn hb ht hx hy _) (turns_nonneg hn hb ht hy hx _)

theorem pair_cont (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hx : inside x)
    (hy : inside y) (v : Coord n) : Continuous (pair b t x v y) :=
  (turns_cont hn hb ht hx hy).mul
    ((turns_cont hn hb ht hy hx).comp (continuous_const.sub continuous_id))

theorem pair_int (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hx : inside x)
    (hy : inside y) (v : Coord n) : Integrable (pair b t x v y) := by
  refine (middle_int hn hb ht ht hx hx hy v).re.mono'
    (pair_cont hn hb ht hx hy v).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (pair_pos hn hb ht hx hy _ _)]
  change _ ≤ ((turns b t x y w : ℂ) * wrapped b t y x (wrap (v-w))).re
  rw [Complex.re_ofReal_mul]
  apply mul_le_mul_of_nonneg_left _ (turns_nonneg hn hb ht hx hy _)
  have H := pointwise hn hb ht hy hx (v-w)
  have h := H.summable.le_tsum (0 : WindingIndex n) (fun _ _ => turns_nonneg hn hb ht hy hx _)
  rw [H.tsum_eq,show grid (0 : WindingIndex n) = 0 by ext; simp [grid],add_zero] at h
  exact h

theorem pair_radial_int (ref : Reference μ) (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (v : Coord n) :
    Integrable (fun y => ∫ w, pair b t x v y w) (law 0 μ) := by
  have hn' : 0 < n := by omega
  have hm : Measurable (fun p : Lift n => pair b t x v p.1 p.2) :=
    (turns_meas hn' _ _ measurable_const measurable_fst measurable_snd).mul
      (turns_meas hn' _ _ measurable_fst measurable_const (by fun_prop))
  refine (middle_integral ref hn hb ht ht hx hx v).1.re.mono'
    hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [ref.law_inside 0] with y hy
  rw [Real.norm_of_nonneg (integral_nonneg (pair_pos hn hb ht hx hy _))]
  have H := angular_sum hn hb ht ht hx hx hy v
  have h := H.summable.le_tsum (0 : WindingIndex n) (fun _ _ =>
    integral_nonneg (pair_pos hn hb ht hx hy _))
  rw [H.tsum_eq,show grid (0 : WindingIndex n) = 0 by ext; simp [grid],add_zero] at h
  exact h

def difference (b t : ℝ) (x : Coord n) (k : WindingIndex n) (p : Point n) :=
  ∑' j, sheet b t x j p * sheet b t x (j-k) p

theorem difference_meas (hn : 0 < n) (b t : ℝ) (x : Coord n) (k : WindingIndex n) :
    Measurable (difference b t x k) :=
  Measurable.tsum (f := fun j p => sheet b t x j p * sheet b t x (j-k) p)
    fun _ => (sheet_meas hn _ _ _ _).mul (sheet_meas hn _ _ _ _)

theorem unfold_nonneg {f : Coord n → ℝ} (hc : Continuous f) (hi' : Integrable f)
    (hp : ∀ w, 0 ≤ f w) :
    (∫⁻ u : Torus n, ∑' j : WindingIndex n, ENNReal.ofReal (f (Period.repr u + grid j))) =
      ENNReal.ofReal (∫ w, f w) := by
  have hi := unfold_sum hi'
  have hm (j : WindingIndex n) :
      Measurable (fun u : Torus n => ENNReal.ofReal (f (Period.repr u + grid j))) :=
    (hc.measurable.comp ((repr_meas n).add measurable_const)).ennreal_ofReal
  rw [lintegral_tsum (fun j => (hm j).aemeasurable)]
  rw [← hi.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (f := fun j : WindingIndex n => ∫ u : Torus n, f (Period.repr u + grid j))
    (fun _ => integral_nonneg fun _ => hp _) hi.summable]
  exact tsum_congr fun j =>
    (ofReal_integral_eq_lintegral_ofReal (shift_int hc j) (.of_forall fun _ => hp _)).symm

theorem angular_difference (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (hy : inside y) (k : WindingIndex n) :
    ∫⁻ u : Torus n, difference b t x k (y,u) =
      ENNReal.ofReal (∫ w, pair b t x (grid k) y w) := by
  let f := pair b t x (grid k) y
  have hc : Continuous f := pair_cont hn hb ht hx hy _
  have hi : Integrable f := pair_int hn hb ht hx hy _
  have hp : ∀ w, 0 ≤ f w := pair_pos hn hb ht hx hy _
  have he (j : WindingIndex n) (u : Torus n) :
      sheet b t x j (y,u) * sheet b t x (j-k) (y,u) =
        ENNReal.ofReal (f (Period.repr u + grid j)) := by
    simp only [sheet,density,f,pair]
    rw [← ENNReal.ofReal_mul (turns_nonneg hn hb ht hx hy _),
      show grid k - (Period.repr u + grid j) = -(Period.repr u + grid (j-k)) by
        ext i; simp [grid]; ring,turns_symm]
  simp only [difference,he]
  exact unfold_nonneg hc hi hp

theorem difference_mass [IsFiniteMeasure μ] (ref : Reference μ)
    (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hx : inside x) (k : WindingIndex n) :
    ∫⁻ p, difference b t x k p ∂base μ = density b (t+t) x (x,grid k) := by
  rw [base,lintegral_prod _ (difference_meas (show 0 < n by omega) b t x k).aemeasurable]
  change _ = ENNReal.ofReal (turns b (t+t) x x (grid k))
  rw [← turns_semigroup ref hn hb ht ht hx hx]
  change _ = ENNReal.ofReal (∫ y, ∫ w, pair b t x (grid k) y w ∂volume ∂law 0 μ)
  have he := ofReal_integral_eq_lintegral_ofReal (pair_radial_int ref hn hb ht hx (grid k))
    ((ref.law_inside 0).mono fun _ hy => integral_nonneg (pair_pos hn hb ht hx hy (grid k)))
  refine Eq.trans ?_ he.symm
  apply lintegral_congr_ae
  filter_upwards [ref.law_inside 0] with y hy
  exact angular_difference hn hb ht hx hy k

end FlagAreas.Pinned
