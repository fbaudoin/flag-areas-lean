module

public import FlagAreas.Period.Composition

/-! Periodization at every fixed endpoint, including a return to the starting point. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Period

variable {n : ℕ} {x y z : Coord n} {b t s : ℝ}

def kernel (b t : ℝ) (x y v : Coord n) := (wrapped b t x y (wrap v)).re

theorem pointwise (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (hy : inside y) (v : Coord n) :
    HasSum (fun k : WindingIndex n => turns b t x y (v+grid k)) (kernel b t x y v) := by
  obtain ⟨μ,_,ref⟩ := reference_exists (show 0 < n by omega)
  have hn' : 0 < n := by omega
  have hh := half_pos ht
  have H := middle_integral ref hn hb hh hh hx hy v
  let G (k : WindingIndex n) (z : Coord n) :=
    ∫ w, turns b (t/2) x z w * turns b (t/2) z y (v+grid k-w)
  have hm (k : WindingIndex n) : Measurable (G k) := by
    have H' : Measurable (fun p : Coord n × Coord n =>
        turns b (t/2) x p.1 p.2 * turns b (t/2) p.1 y (v+grid k-p.2)) :=
      (turns_meas hn' _ _ measurable_const measurable_fst measurable_snd).mul
        (turns_meas hn' _ _ measurable_fst measurable_const (by fun_prop))
    exact H'.stronglyMeasurable.integral_prod_right'.measurable
  have hp : ∀ᵐ z ∂law 0 μ, ∀ k, 0 ≤ G k z := by
    filter_upwards [ref.law_inside 0] with z hz k
    exact integral_nonneg fun w => mul_nonneg (turns_nonneg hn hb hh hx hz _)
      (turns_nonneg hn hb hh hz hy _)
  have hs : ∀ᵐ z ∂law 0 μ, HasSum (fun k => G k z) (middle b (t/2) (t/2) x y v z).re :=
    (ref.law_inside 0).mono fun _ hz => angular_sum hn hb hh hh hx hy hz v
  have he := integrate_nonneg H.1.re (fun k => (hm k).aestronglyMeasurable) hp hs
  have e (k : WindingIndex n) : ∫ z, G k z ∂law 0 μ = turns b t x y (v+grid k) := by
    simpa only [G,add_halves] using turns_semigroup ref hn hb hh hh hx hy (v+grid k)
  simp_rw [e,integral_re H.1,H.2,add_halves] at he
  exact he

theorem kernel_pos (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hx : inside x) (hy : inside y) : 0 < kernel b t x y 0 := by
  have h := pointwise hn hb ht hx hy 0
  rw [← h.tsum_eq]
  refine lt_of_lt_of_le ?_ (h.summable.le_tsum (0 : WindingIndex n)
    (fun _ _ => turns_nonneg hn hb ht hx hy _))
  rw [zero_add,show grid (0 : WindingIndex n) = 0 by ext;simp [grid]]
  exact turns_zero hn hb ht hx hy

def loopWeight (b t : ℝ) (x : Coord n) (k : WindingIndex n) :=
  turns b t x x (grid k) / kernel b t x x 0

theorem loop_probability (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hx : inside x) :
    (∀ k, 0 ≤ loopWeight b t x k) ∧ HasSum (loopWeight b t x) 1 := by
  have hp := kernel_pos hn hb ht hx hx
  refine ⟨fun k => div_nonneg (turns_nonneg hn hb ht hx hx _) hp.le,?_⟩
  have H := (pointwise hn hb ht hx hx 0).div_const (kernel b t x x 0)
  simp only [zero_add,div_self hp.ne'] at H
  exact H

end FlagAreas.Period
