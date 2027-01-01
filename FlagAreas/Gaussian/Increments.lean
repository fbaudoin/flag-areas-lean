module

public import FlagAreas.Gaussian.Mesh

/-! The joint conditional characteristic function, in terms of integrated covariances. -/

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

abbrev Blocks (n d : ℕ) := Fin d → State n
abbrev Frequencies (n d : ℕ) := PiLp 2 (fun _ : Fin d => State n)

def increments (A : ℝ → Ω → State n) (τ : ℕ → ℝ≥0) (d : ℕ) (x : Ω) : Blocks n d :=
  fun i => A (τ (i.val+1)) x - A (τ i.val) x

def blockCov (B : Cov n) (Y : ℝ → Ω → Coord n) (τ : ℕ → ℝ≥0) (d : ℕ)
    (x : Ω) (i : Fin d) : Cov n :=
  covariance B Y (τ (i.val+1)) x - covariance B Y (τ i.val) x

def jointPhase (w : Frequencies n d) (z : Blocks n d) :=
  Complex.exp (↑(inner ℝ (WithLp.toLp 2 z) w) * Complex.I)

def jointExp (C : Fin d → Cov n) (w : Frequencies n d) : ℂ :=
  ∏ i, (Real.exp (-(quadratic (C i) (w i) / 2)) : ℂ)

def extendFreq (w : Frequencies n d) (i : ℕ) : Coord n :=
  if hi : i < d then (w ⟨i,hi⟩).ofLp else 0

omit m in
theorem phase_prod (A : ℝ → Ω → State n) (τ : ℕ → ℝ≥0) (w : Frequencies n d) (x : Ω) :
    ratios (ph A) τ (extendFreq w) d x = jointPhase w (increments A τ d x) := by
  unfold ratios jointPhase
  rw [← Fin.prod_univ_eq_prod_range,PiLp.inner_apply,Complex.ofReal_sum,Finset.sum_mul,
    Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  simp only [ph,phase,mode,extendFreq,dite_eq_left i.isLt,Pi.one_apply,Real.log_one,zero_mul,
    Finset.sum_const_zero,Complex.ofReal_zero,zero_add,← Complex.exp_sub,← sub_mul,
    ← Complex.ofReal_sub,← Finset.sum_sub_distrib]
  congr 1
  simp [increments,PiLp.inner_apply,mul_comm,sub_mul,mul_sub]

theorem discount_prod (p : InteriorPaths P Y A) (B : Cov n)
    (τ : ℕ → ℝ≥0) (w : Frequencies n d) :
    ∀ᵐ x ∂P, ratios (dc B Y) τ (extendFreq w) d x = jointExp (blockCov B Y τ d x) w := by
  have H (i : Fin d) (t : ℝ≥0) : ∀ᵐ x ∂P, dc B Y (w i) t x =
      (Real.exp (-(quadratic (covariance B Y t x) (w i) / 2)) : ℂ) := by
    filter_upwards [cost_cont p B (w i),integrated p B (w i) t.val_nonneg] with x hx he
    erw [dc,discount_eq hx t.val_nonneg,he]
    rfl
  filter_upwards [ae_all_iff.mpr (fun i : Fin d => H i (τ (i.val+1))),
    ae_all_iff.mpr (fun i : Fin d => H i (τ i.val))] with x h₁ h₂
  unfold ratios jointExp
  rw [← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  simp only [extendFreq,dite_eq_left i.isLt]
  rw [h₁ i,h₂ i,← Complex.ofReal_div,← Real.exp_sub]
  simp only [blockCov,quadratic,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,sub_div,neg_sub,neg_sub_neg]

def MeshFormula (B : Cov n) (P : Measure Ω) (Y : ℝ → Ω → Coord n)
    (A : ℝ → Ω → State n) : Prop :=
  ∀ {τ : ℕ → ℝ≥0} {d : ℕ} {T : ℝ≥0}, Monotone τ → τ d ≤ T → ∀ w : Frequencies n d,
    P[fun x => jointPhase w (increments A τ d x) | history Y T] =ᵐ[P]
      fun x => jointExp (blockCov B Y τ d x) w

theorem ChartModel.increments [IsProbabilityMeasure P] (hp : ChartModel P ℱ U r B a) :
    MeshFormula B P (massPath (rowPath U r)) (wind (rowPath U r)) := by
  intro τ d T h ht w
  have H := hp.future h (extendFreq w) ht
  rw [show ratios (ph (wind (rowPath U r))) τ (extendFreq w) d =
    fun x => jointPhase w (Gaussian.increments (wind (rowPath U r)) τ d x)
      from funext (phase_prod _ _ _)] at H
  exact H.trans (discount_prod hp.interior B τ w)

end FlagAreas.Gaussian
