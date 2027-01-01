module

public import FlagAreas.Jacobi.Normalize

/-! Separating the first coordinate in a Dirichlet integral. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Koornwinder

open FlagAreas.Jacobi

variable {n d m k : ℕ}

def base : (n : ℕ) → Measure (Coord (n+1))
  | 0 => Measure.dirac 1
  | n+1 => ((segment n).prod (base n)).map splitPoint

instance finite_base (n : ℕ) : IsFiniteMeasure (base n) := by
  induction n with
  | zero => rw [base];infer_instance
  | succ n ih => rw [base];infer_instance

theorem reference (n : ℕ) : Reference (base n) := by
  induction n with
  | zero =>
    rw [base]
    constructor
    · simp [inside]
    · intro v hv
      have h := (Gamma_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (hv 0))).ne'
      simp [mon,normConst,total,h]
  | succ n ih => exact step ih

def distLaw (u : Coord (n+1)) := law u (base n)

instance probability (u : Coord (n+1)) : IsProbabilityMeasure (distLaw u) :=
  (reference n).probability u (Nat.succ_pos n)

theorem support (u : Coord (n+1)) : ∀ᵐ z ∂distLaw u, Simplex z :=
  ((reference n).law_inside u).mono fun _ hz => hz.simplex

def avg (u : Coord (n+1)) (F : Coord (n+1) → ℝ) := ∫ z, F z ∂distLaw u

theorem avg_eq (u : Coord (n+1)) (F : Coord (n+1) → ℝ) :
    avg u F = ∫ z, weight u z * F z ∂base n := by
  rw [avg,distLaw,law,integral_withDensity_eq_integral_toReal_smul (weight_meas u).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [(reference n).support] with z hz
  rw [ENNReal.toReal_ofReal (weight_pos u (Nat.succ_pos n) hz).le,smul_eq_mul]

def rest {n : ℕ} {α : Type*} (u : Fin (n+1) → α) := u ∘ Fin.succ

def first (u : Coord (n+2)) := 1 + |u 0|

def last (u : Coord (n+2)) := total (params (rest u))

theorem first_pos (u : Coord (n+2)) : 0 < first u := by unfold first;positivity

theorem last_pos (u : Coord (n+2)) : 0 < last u :=
  total_pos (Nat.succ_pos n) (fun _ => abs_nonneg _)

theorem total_eq (u : Coord (n+2)) : total (params u) = first u + last u := by
  simp only [first,last,total,params,Fin.sum_univ_succ,rest,Function.comp_apply,Nat.cast_succ]
  ring

theorem segment_pair (u : Coord (n+2)) (f : ℝ → ℝ) :
    ∫ s, (s ^ |u 0| * (1-s) ^ (∑ i, params (rest u) i)) * f s ∂segment n =
      pair (first u) (last u) f := by
  rw [Dirichlet.segment,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  have h := sub_pos.mpr hz.2
  rw [ENNReal.toReal_ofReal (pow_nonneg h.le _),smul_eq_mul,Jacobi.density,first,last,total,
    Nat.cast_succ,add_sub_cancel_left,show (n:ℝ)+1+∑ i, params (rest u) i - 1 =
      n + ∑ i, params (rest u) i by ring,Real.rpow_add h,Real.rpow_natCast]
  ring

theorem split_avg (u : Coord (n+2)) {F : Coord (n+2) → ℝ} (hF : Continuous F)
    (f : ℝ → ℝ) (g : Coord (n+1) → ℝ)
    (he : ∀ z x, z ∈ Ioo (0:ℝ) 1 → inside x → F (splitPoint (z,x)) = f z * g x) :
    avg u F = pair (first u) (last u) f / beta (first u) (last u) * avg (rest u) g := by
  rw [avg_eq,base,integral_map split_meas.aemeasurable
    (show Measurable (fun z => weight u z * F z) from (weight_meas u).mul hF.measurable).aestronglyMeasurable,avg_eq]
  let A (s : ℝ) := (s ^ |u 0| * (1-s) ^ (∑ i, params (rest u) i)) * f s
  let B (x : Coord (n+1)) := weight (rest u) x * g x
  rw [← segment_pair,div_mul_eq_mul_div,← integral_prod_mul A B,← integral_div]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (segment_mem n),
    Measure.quasiMeasurePreserving_snd.ae (reference n).support] with z hz hx
  dsimp only [A,B]
  rw [he _ _ hz hx,weight,weight,mon_split (params u) hz hx,
    ← normConst_succ (Nat.succ_pos n) (params u) (fun _ => abs_nonneg _)]
  simp only [first,last,div_mul_eq_div_div]
  unfold params rest Function.comp
  ring

end FlagAreas.Koornwinder
