module

public import FlagAreas.Gaussian.Transfer

/-! Conditional Fourier ratioss for a finite sequence of increments. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching FlagAreas.Geometry FlagAreas.Endpoint
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {Z W : ℝ → Ω → ℂ} {f g : Ω → ℂ} {u : Coord n} {b : ℝ} {k : Index n}
    {E : Set Ω} {S T : ℝ≥0}
    {B : Cov n} {U : ℝ → Ω → Frame n} {r : Fin n} {a : Coord n}
    {τ : ℕ → ℝ≥0} {v : ℕ → Coord n} {d : ℕ}

def ratios (Z : Coord n → ℝ → Ω → ℂ) (τ : ℕ → ℝ≥0) (v : ℕ → Coord n)
    (d : ℕ) (x : Ω) : ℂ :=
  ∏ i ∈ Finset.range d, Z (v i) (τ (i+1)) x / Z (v i) (τ i) x

omit m in
theorem ratios_succ (Z : Coord n → ℝ → Ω → ℂ) (τ : ℕ → ℝ≥0) (v : ℕ → Coord n) (d : ℕ) :
    ratios Z τ v (d+1) = fun x =>
      ratios Z τ v d x * (Z (v d) (τ (d+1)) x / Z (v d) (τ d) x) := by
  funext x
  exact Finset.prod_range_succ _ _

omit m in
theorem phase_norm (u : Coord n) (A : ℝ → Ω → State n) (t : ℝ) (x : Ω) :
    ‖phase u A t x‖ = 1 := by simp [phase,mode,Complex.norm_exp]

abbrev ph (A : ℝ → Ω → State n) (u : Coord n) := phase u A
abbrev dc (B : Cov n) (Y : ℝ → Ω → Coord n) (u : Coord n) := discount (cost B u Y)

omit m in
theorem ratios_norm (A : ℝ → Ω → State n) (τ : ℕ → ℝ≥0) (v : ℕ → Coord n) (d : ℕ) (x : Ω) :
    ‖ratios (ph A) τ v d x‖ = 1 := by simp [ratios,norm_prod,ph,phase_norm]

theorem ratios_meas (h : Monotone τ) (v : ℕ → Coord n) (d : ℕ)
    {Z : Coord n → ℝ → Ω → ℂ} (hm : ∀ u, Observed ℱ (Z u)) :
    Measurable[ℱ (τ d)] (ratios Z τ v d) := by
  have H (u : Coord n) (i : ℕ) (hi : i ≤ d) : Measurable[ℱ (τ d)] (Z u (τ i)) := by
    have hc := hm u (τ i) (τ i).val_nonneg
    rw [Real.toNNReal_coe] at hc
    exact hc.mono (ℱ.mono (h hi)) le_rfl
  let _ := ℱ (τ d)
  apply Finset.measurable_prod
  intro i hi
  exact (H _ (i+1) (Finset.mem_range.mp hi)).div (H _ i (Finset.mem_range.mp hi).le)

omit m in
theorem ratios_past (h : Monotone τ) (v : ℕ → Coord n) (d : ℕ)
    (Y : ℝ → Ω → Coord n) (B : Cov n) :
    Measurable[history Y (τ d)] (ratios (dc B Y) τ v d) := by
  have H (u : Coord n) (i : ℕ) (hi : i ≤ d) :
      Measurable[history Y (τ d)] (dc B Y u (τ i)) :=
    (discount_past B u Y (τ i)).mono (history_mono Y (h hi)) le_rfl
  let _ := history Y (τ d)
  apply Finset.measurable_prod
  intro i hi
  exact (H _ (i+1) (Finset.mem_range.mp hi)).div (H _ i (Finset.mem_range.mp hi).le)

variable [IsProbabilityMeasure P]

theorem ChartModel.mesh (hp : ChartModel P ℱ U r B a) (h : Monotone τ)
    (v : ℕ → Coord n) (d : ℕ) :
    P[ratios (ph (wind (rowPath U r))) τ v d | history (massPath (rowPath U r)) (τ d)] =ᵐ[P]
      ratios (dc B (massPath (rowPath U r))) τ v d := by
  let Y := massPath (rowPath U r)
  let A := wind (rowPath U r)
  have hy : ∀ t, 0 ≤ t → ∀ᵐ x ∂P, Simplex (Y t x) :=
    fun t _ => ae_of_all _ fun x => ⟨weights_mem (U t x) r,weights_sum (U t x) r⟩
  induction d with
  | zero =>
    have H := (history_le (masses_obs hp.cont r) (τ 0)).trans (ℱ.le _)
    unfold ratios
    simpa using
      (Filter.EventuallyEq.of_eq (condExp_const (μ := P) H (1:ℂ)))
  | succ d ih =>
    rw [ratios_succ,ratios_succ]
    have hb : ∀ᵐ x ∂P, ‖Gaussian.ratios (ph A) τ v d x‖ ≤ 1 :=
      .of_forall fun x => (ratios_norm _ _ _ _ x).le
    have hc : ∀ᵐ x ∂P, ‖Gaussian.ratios (dc B Y) τ v d x‖ ≤ 1 := by
      filter_upwards [ih,ae_bdd_norm_condExp_of_ae_bdd_norm (m := history Y (τ d)) hb] with x hx hw
      exact hx ▸ hw
    exact transfer (phase_tests hp (v d)) (discount_tests hp (v d)) hy
      (ratios_meas h v d (Z := ph A) (fun u => (phase_tests hp u).obs)) hb
      (ratios_past h v d Y B) hc (discount_past B (v d) Y)
      (fun x => by simp [discount]) (phase_norm _ _ _) ih (h (Nat.le_succ d))

theorem ChartModel.future (hp : ChartModel P ℱ U r B a) (h : Monotone τ)
    (v : ℕ → Coord n) (ht : τ d ≤ T) :
    P[ratios (ph (wind (rowPath U r))) τ v d | history (massPath (rowPath U r)) T] =ᵐ[P]
      ratios (dc B (massPath (rowPath U r))) τ v d := by
  let Y := massPath (rowPath U r)
  let A := wind (rowPath U r)
  have hy : ∀ t, 0 ≤ t → ∀ᵐ x ∂P, Simplex (Y t x) :=
    fun t _ => ae_of_all _ fun x => ⟨weights_mem (U t x) r,weights_sum (U t x) r⟩
  have ih := hp.mesh h v d
  have hb : ∀ᵐ x ∂P, ‖ratios (ph A) τ v d x‖ ≤ 1 :=
    .of_forall fun x => (ratios_norm _ _ _ _ x).le
  have hc : ∀ᵐ x ∂P, ‖ratios (dc B Y) τ v d x‖ ≤ 1 := by
    filter_upwards [ih,ae_bdd_norm_condExp_of_ae_bdd_norm (m := history Y (τ d)) hb] with x hx hw
    exact hx ▸ hw
  have H := transfer (phase_tests hp 0) (discount_tests hp 0) hy
    (ratios_meas h v d (Z := ph A) (fun u => (phase_tests hp u).obs)) hb
    (ratios_past h v d Y B) hc (discount_past B 0 Y)
    (fun x => by simp [discount]) (phase_norm _ _ _) ih ht
  have he (t : ℝ) (x : Ω) : phase 0 A t x = 1 := by simp [phase,mode]
  change P[fun x => ratios (ph A) τ v d x * (phase 0 A T x / phase 0 A (τ d) x) |
    history Y T] =ᵐ[P] _ at H
  simp only [he,div_one,mul_one] at H
  refine H.trans ?_
  filter_upwards [cost_cont hp.interior B 0] with x hx
  erw [discount_eq hx T.val_nonneg,discount_eq hx (τ d).val_nonneg]
  simp [Y,cost,potential,quadratic]


end FlagAreas.Gaussian
