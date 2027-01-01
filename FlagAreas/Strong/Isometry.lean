module

public import FlagAreas.Rotate.Freeze
public import Mathlib.Probability.Independence.Integration

/-! Exact second moments of predictable scalar sums, including inactive axes. -/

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

theorem independent (b : Brownian P ℱ B c) (hs : 0 ≤ s) (ht : s ≤ t)
    {Y : Ω → ℝ} (hy : Measurable[ℱ s.toNNReal] Y) (i j : Fin n) :
    IndepFun Y (fun x => B i j t x - B i j s x) P := by
  have H : IndepFun Y (delta B s t) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hy.mono (ℱ.le _) le_rfl).aemeasurable
      ((Rotate.delta_meas b hs ht).mono (ℱ.le _) le_rfl).aemeasurable, Rotate.split b hs ht hy]
    have hu : MeasurableSet[ℱ s.toNNReal] univ := by let _ := ℱ s.toNNReal; exact .univ
    have e := b.law hs ht hu
    rw [Measure.restrict_univ,measure_univ,one_smul] at e
    rw [e]
  exact H.comp measurable_id (measurable_pi_apply (i,j))

theorem step (b : Brownian P ℱ B c) (hs : 0 ≤ s) (ht : s ≤ t)
    {Z H : Ω → ℝ} (hz : Measurable[ℱ s.toNNReal] Z) (hh : Measurable[ℱ s.toNNReal] H)
    (iz : MemLp Z 2 P) (ih : MemLp H 2 P) (i j : Fin n) :
    let D := fun x => B i j t x - B i j s x
    MemLp (fun x => Z x + H x * D x) 2 P ∧
    (∫ x, (Z x + H x * D x)^2 ∂P) = (∫ x, (Z x)^2 ∂P) +
      (∫ x, (H x)^2 ∂P) * ((c (i,j) : ℝ) * (t-s)) := by
  intro D
  have h := b.law.coordinate_of_meas (fun _ ht i j => (b.adapted i j _ ht).mono
    (ℱ.le _) le_rfl) hs ht i j
  have id' : MemLp D 2 P := h.memLp (memLp_id_gaussianReal' _ (by simp))
  have e : (∫ x, D x ∂P) = 0 :=
    (h.integral_comp (f := fun x => x) measurable_id.aestronglyMeasurable).trans
      integral_id_gaussianReal
  have e' : (∫ x, (D x)^2 ∂P) = (c (i,j) : ℝ) * (t-s) := by
    refine (h.integral_comp (f := fun x => x^2) (by fun_prop)).trans ?_
    have v := variance_fun_id_gaussianReal (μ := 0) (v := c (i,j) * (t-s).toNNReal)
    rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable, integral_id_gaussianReal] at v
    simpa [Real.coe_toNNReal _ (sub_nonneg.mpr ht)] using v
  have p : IndepFun (Z * H) D P := independent b hs ht (hz.mul hh) i j
  have q : IndepFun (fun x => H x ^ 2) (fun x => D x ^ 2) P :=
    (independent b hs ht hh i j).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have ip := iz.integrable_mul ih
  have jd := id'.integrable (by norm_num)
  have ix := (p.integrable_mul ip jd).const_mul 2
  have iy := q.integrable_mul ih.integrable_sq id'.integrable_sq
  have eq : (fun x => (Z x + H x * D x)^2) =
      (fun x => Z x ^ 2) + (fun x => 2 * ((Z * H) * D) x) +
        (fun x => H x ^ 2) * (fun x => D x ^ 2) := by
    ext x
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  constructor
  · rw [memLp_two_iff_integrable_sq (f := fun x => Z x + H x * D x) (iz.aestronglyMeasurable.add (ih.aestronglyMeasurable.mul id'.aestronglyMeasurable)),eq]
    exact (iz.integrable_sq.add ix).add iy
  · rw [eq,integral_add' (iz.integrable_sq.add ix) iy,integral_add' iz.integrable_sq ix,
      integral_const_mul,p.integral_mul_eq_mul_integral ip.1 jd.1,
      q.integral_mul_eq_mul_integral ih.integrable_sq.1 id'.integrable_sq.1,e,e']
    ring


def sum (H : ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (M : Mesh t) (N k : ℕ) (x : Ω) :=
  ∑ l ∈ Finset.range k, H (M.time N l) x * (W (M.time N (l+1)) x - W (M.time N l) x)

theorem isometry (b : Brownian P ℱ B c) (ht : 0 ≤ t) (M : Mesh t)
    {H : ℝ → Ω → ℝ} (hh : ∀ s ∈ Icc 0 t, Measurable[ℱ s.toNNReal] (H s))
    (ih : ∀ s ∈ Icc 0 t, MemLp (H s) 2 P) (i j : Fin n) (N k : ℕ) (hk : k ≤ M.size N) :
    Measurable[ℱ (M.time N k).toNNReal] (sum H (B i j) M N k) ∧
    MemLp (sum H (B i j) M N k) 2 P ∧
    (∫ x, (sum H (B i j) M N k x)^2 ∂P) =
      ∑ l ∈ Finset.range k, (∫ x, (H (M.time N l) x)^2 ∂P) *
        ((c (i,j) : ℝ) * (M.time N (l+1) - M.time N l)) := by
  induction k with
  | zero =>
    rw [show sum H (B i j) M N 0 = fun _ => 0 by ext; simp [sum]]
    simp only [Finset.range_zero,Finset.sum_empty,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,integral_zero]
    refine ⟨?_, memLp_const _, trivial⟩
    let _ := ℱ (M.time N 0).toNNReal
    exact measurable_const
  | succ k ind =>
    have h := M.mem ht (Nat.le_of_succ_le hk)
    obtain ⟨hz,iz,ez⟩ := ind (Nat.le_of_succ_le hk)
    have ht' := M.step ht N k
    have e : sum H (B i j) M N (k+1) = fun x => sum H (B i j) M N k x +
        H (M.time N k) x * (B i j (M.time N (k+1)) x - B i j (M.time N k) x) := by
      ext x
      simp only [sum,Finset.sum_range_succ]
    rw [e,Finset.sum_range_succ,← ez]
    refine ⟨?_,step b h.1 ht' hz (hh _ h) iz (ih _ h) i j⟩
    have inc := ℱ.mono (Real.toNNReal_mono ht')
    have hb := b.adapted i j _ h.1
    have hb2 := b.adapted i j _ (h.1.trans ht')
    have hh2 := hh _ h
    let _ := ℱ (M.time N (k+1)).toNNReal
    exact (hz.mono inc le_rfl).add ((hh2.mono inc le_rfl).mul
      (hb2.sub (hb.mono inc le_rfl)))

end FlagAreas.Strong
