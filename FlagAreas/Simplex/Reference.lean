module

public import FlagAreas.Simplex.Beta

/-! The simplex reference measure and its Mellin integrals. -/

open Filter Topology MeasureTheory Set Real
open FlagAreas.Endpoint

@[expose] public noncomputable section

namespace FlagAreas.Dirichlet

variable {n : ℕ}

def inside (x : Coord n) := (∀ j, 0 < x j) ∧ ∑ j, x j = 1

theorem inside.simplex {x : Coord n} (h : inside x) : Simplex x := by
  refine ⟨fun i => ⟨(h.1 i).le,?_⟩,h.2⟩
  rw [← h.2]
  exact Finset.single_le_sum (f := x) (fun j _ => (h.1 j).le) (Finset.mem_univ _)

theorem inside_meas : MeasurableSet {y : Coord n | inside y} := by
  simp only [inside,ofPred_and,ofPred_forall]
  exact (MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioi).inter
    (measurableSet_eq_fun (by fun_prop) measurable_const)

def mon (v x : Coord n) := ∏ j, x j ^ (v j)

def total (v : Coord n) : ℝ := n + ∑ j, v j

def normConst (v : Coord n) := (∏ j, Gamma (1+v j)) / Gamma (total v)

theorem total_pos (hn : 0 < n) {v : Coord n} (hv : ∀ j, 0 ≤ v j) : 0 < total v :=
  add_pos_of_pos_of_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hv j)

theorem normConst_pos (hn : 0 < n) {v : Coord n} (hv : ∀ j, 0 ≤ v j) :
    0 < normConst v :=
  div_pos (Finset.prod_pos fun i _ => Gamma_pos_of_pos (add_pos_of_pos_of_nonneg
    zero_lt_one (hv i))) (Gamma_pos_of_pos (total_pos hn hv))

structure Reference (μ : Measure (Coord n)) : Prop where
  support : ∀ᵐ x ∂μ, inside x
  integral : ∀ v : Coord n, (∀ i, 0 ≤ v i) → (∫ x, mon v x ∂μ) = normConst v

def splitPoint (z : ℝ × Coord n) : Coord (n+1) :=
  Fin.cons z.1 (fun i => (1-z.1) * z.2 i)

theorem split_meas : Measurable (splitPoint (n := n)) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases <;> simp only [splitPoint,Fin.cons_zero,Fin.cons_succ] <;> fun_prop

theorem split_inside {z : ℝ × Coord n} (hs : z.1 ∈ Ioo (0:ℝ) 1) (hx : inside z.2) :
    inside (splitPoint z) := by
  constructor
  · intro j
    cases j using Fin.cases
    · exact hs.1
    · exact mul_pos (sub_pos.mpr hs.2) (hx.1 _)
  · rw [Fin.sum_univ_succ]
    simp only [splitPoint,Fin.cons_zero,Fin.cons_succ,← Finset.mul_sum,hx.2]
    ring

theorem mon_split (v : Coord (n+1)) {z : ℝ × Coord n} (hs : z.1 ∈ Ioo (0:ℝ) 1)
    (hx : inside z.2) :
    mon v (splitPoint z) =
      (z.1 ^ (v 0) * (1-z.1) ^ (∑ i : Fin n, v i.succ)) * mon (v ∘ Fin.succ) z.2 := by
  have h := sub_pos.mpr hs.2
  rw [mon,Fin.prod_univ_succ]
  simp only [splitPoint,Fin.cons_zero,Fin.cons_succ,mon,Function.comp_apply]
  have he (i : Fin n) : ((1-z.1) * z.2 i) ^ (v i.succ) = (1-z.1) ^ (v i.succ) * (z.2 i) ^ (v i.succ) := Real.mul_rpow h.le (hx.1 i).le
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Real.rpow_sum_of_pos h,mul_assoc]

open ProbabilityTheory

theorem normConst_succ (hn : 0 < n) (v : Coord (n+1)) (hv : ∀ i, 0 ≤ v i) :
    beta (1+v 0) (total (v ∘ Fin.succ)) * normConst (v ∘ Fin.succ) = normConst v := by
  have h := (Gamma_pos_of_pos (total_pos hn (v := v ∘ Fin.succ) fun i => hv i.succ)).ne'
  have e : total v = 1 + v 0 + total (v ∘ Fin.succ) := by
    simp only [total,Fin.sum_univ_succ,Function.comp_apply,Nat.cast_add,Nat.cast_one]
    ring
  rw [beta,normConst,normConst,e,Fin.prod_univ_succ]
  simp only [Function.comp_apply]
  field_simp


theorem step {μ : Measure (Coord (n+1))} [IsFiniteMeasure μ] (h : Reference μ) :
    Reference (((segment n).prod μ).map splitPoint) := by
  have H : ∀ᵐ z ∂(segment n).prod μ, z.1 ∈ Ioo (0:ℝ) 1 ∧ inside z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (segment_mem n)).and
      (Measure.quasiMeasurePreserving_snd.ae h.support)
  constructor
  · exact (ae_map_iff split_meas.aemeasurable inside_meas).mpr
      (H.mono fun _ hz => split_inside hz.1 hz.2)
  · intro v hv
    have hm : Measurable (mon v) := by unfold mon; fun_prop
    rw [integral_map split_meas.aemeasurable hm.aestronglyMeasurable]
    let w : Coord (n+1) := v ∘ Fin.succ
    calc
      _ = ∫ z, (z.1 ^ (v 0) * (1-z.1) ^ (∑ i, w i)) * mon w z.2 ∂(segment n).prod μ :=
        integral_congr_ae (H.mono fun _ hz => mon_split v hz.1 hz.2)
      _ = _ := by
        rw [integral_prod_mul (fun s : ℝ => s ^ (v 0) * (1-s) ^ (∑ i, w i)) (mon w),
          h.integral w (fun i => hv i.succ),
          segment_integral _ _ (hv 0) (Finset.sum_nonneg fun i _ => hv i.succ),
          ← normConst_succ (Nat.succ_pos n) v hv]
        simp only [total,Nat.cast_succ,w]

theorem reference_exists (hn : 0 < n) :
    ∃ μ : Measure (Coord n), IsFiniteMeasure μ ∧ Reference μ := by
  cases n with
  | zero => omega
  | succ m =>
    induction m with
    | zero =>
      refine ⟨Measure.dirac 1, inferInstance, ?_, ?_⟩
      · simp [inside]
      · intro v hv
        have h := (Gamma_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (hv 0))).ne'
        simp [mon,normConst,total,h]
    | succ m ih =>
      obtain ⟨μ,hμ,h⟩ := ih (Nat.succ_pos m)
      exact ⟨_,inferInstanceAs (IsFiniteMeasure (((segment m).prod μ).map splitPoint)),step h⟩

end FlagAreas.Dirichlet
