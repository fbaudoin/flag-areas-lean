module

public import FlagAreas.JacobiProcess.Barrier
public import FlagAreas.JacobiProcess.Strong
public import FlagAreas.Normal.Restart

/-! A maximal inequality excludes hits of faces with shape at least one. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}


open FlagAreas.Construction
open scoped NNReal
open SimplexJacobi (raw raw_cont)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Point n} {z : Point n}
open FlagAreas.Normal (center centered mask_major offset later)
open SimplexJacobi (generator)
variable {i : Fin (n+1)} {A : Set Ω}

def Tests (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (X : ℝ → Ω → Point n)
    (u : Shape (n+1)) (i : Fin (n+1)) :=
  ∀ k, LocalTest P ℱ (fun t ω => truncLog i k (X t ω).val)
    (fun t ω => generator u (truncLog i k) (X t ω).val)

theorem no_hit (hu : 1 ≤ (u i).val) {a : ℝ} (ha : 0 < a)
    (hm : MeasurableSet[ℱ 0] A) (hi : ∀ ω ∈ A, a ≤ (X 0 ω).val i)
    (hc : ∀ ω, ContinuousOn (fun s => X s ω) (Ici 0))
    (p : Tests P ℱ X u i) (T : ℝ≥0) :
    P {ω | ω ∈ A ∧ ∃ t ∈ Icc (0:ℝ) T, (X t ω).val i = 0} = 0 := by
  let S := {ω | ω ∈ A ∧ ∃ t ∈ Icc (0:ℝ) T, (X t ω).val i = 0}
  let K := 1/a
  have hk : 0 ≤ K := by unfold K;positivity
  let C := 1 + K + SimplexJacobi.sum u * T
  suffices B : ∀ r : ℝ, 0 ≤ r → r * P.real S ≤ C by
    refine (measureReal_eq_zero_iff (measure_ne_top P S)).mp ?_
    by_contra hne
    have hpos : 0 < P.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    obtain ⟨r, hr⟩ := exists_gt (max 0 (C / P.real S))
    exact (not_lt.mpr (B r (lt_of_le_of_lt (le_max_left _ _) hr).le))
      ((div_lt_iff₀ hpos).mp (lt_of_le_of_lt (le_max_right _ _) hr))
  intro r hr
  obtain ⟨k,hk'⟩ := exists_nat_gt (Real.exp (r+K))
  let F (t : ℝ) (ω : Ω) := truncLog i k (X t ω).val
  have hinit (ω : Ω) (hw : ω ∈ A) : F 0 ω ≤ K := by
    rw [show K = 1/a from rfl,le_div_iff₀ ha,mul_comm]
    apply (mul_le_mul_of_nonneg_right (hi ω hw) (trunc_nonneg i (X 0 ω).property k)).trans
    apply (trunc_bound i (X 0 ω).property k).trans
    exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr ((X 0 ω).property.1 i).2) k)
  have H := (centered (p k) hm).maximal (C := C) (f₀ := 0) hr T
    (.of_forall fun _ => by simp [Normal.center]) (by
      filter_upwards with ω
      by_cases hw : ω ∈ A
      · simp only [Normal.center,indicator_of_mem hw,Pi.sub_apply]
        exact (((trunc_poly i k).continuous.comp continuous_subtypeVal).comp_continuousOn
          (hc ω)).sub continuousOn_const
      simp only [Normal.center,indicator_of_notMem hw]
      exact continuousOn_const) (by
        filter_upwards with ω
        apply mask_major (F := F) (SimplexJacobi.sum_pos u).le hk ω (hinit ω) _ _ T
        · exact fun s _ => (by norm_num : (-1:ℝ) ≤ 0).trans (trunc_nonneg i (X s ω).property k)
        exact fun s _ => drift_le hu (X s ω).property k)
  rw [zero_add] at H
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top P _)) hr) H
  rintro ω ⟨hw,t,ht,hz⟩
  refine ⟨t,ht,?_⟩
  change r < Normal.center A F t ω
  rw [Normal.center,indicator_of_mem hw,Pi.sub_apply]
  have hzero : r+K < F t ω :=
    (Real.lt_log_iff_exp_lt (by positivity : 0 < (k:ℝ)+1)).mpr (by linarith) |>.trans_le (trunc_zero hz k)
  linarith [hinit ω hw]

end FlagAreas.JacobiProcess
