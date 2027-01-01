module

public import FlagAreas.Gaussian.Remove

/-! The area characteristic function conditional on the radial path, §4.2. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching FlagAreas.Geometry FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n} {Z : ℝ → Ω → ℂ}
    {D : Directions n} {B : Cov n} {r : Fin n} {V : Frame n} {U : ℝ → Ω → Frame n}
    {u : Coord n} {b : ℝ} {k : Index n}
    {W : ℝ → Ω → ℂ} {E : Set Ω} {T : ℝ≥0}

def covariance (B : Cov n) (Y : ℝ → Ω → Coord n) (t : ℝ) (x : Ω) : Cov n :=
  fun i j => ∫ s in (0:ℝ)..t, cov B (Y s x) i j

omit m in
theorem horizontal_covariance (Y : ℝ → Ω → Coord n) (t : ℝ) (x : Ω) (i j : Fin n) :
    covariance 0 Y t x i j =
      if i = j then ∫ s in (0:ℝ)..t, (1 - Y s x i) / Y s x i else t := by
  by_cases h : i = j <;> simp [covariance,cov,jointData,h]

theorem integrated (p : InteriorPaths P Y A) (B : Cov n) (u : Coord n) (ht : 0 ≤ t) :
    ∀ᵐ x ∂P, (∫ s in (0:ℝ)..t, cost B u Y s x) =
      quadratic (covariance B Y t x) u / 2 := by
  filter_upwards [p.paths] with x hx
  have H (i j : Fin n) : ContinuousOn (fun s => cov B (Y s x) i j) (Ici 0) := by
    by_cases h : i = j
    · simp only [cov,jointData,h,ite_true]
      exact ((continuousOn_const.sub (hx.1 j)).div (hx.1 j)
        (fun s hs => (hx.2.2 s hs j).1.ne')).add continuousOn_const
    · simp [cov,jointData,h]
      exact continuousOn_const
  let f (i j : Fin n) (s : ℝ) := cov B (Y s x) i j * (u i * u j)
  have hc (i j : Fin n) : ContinuousOn (f i j) (uIcc 0 t) :=
    ((H i j).mono (cut le_rfl ht)).mul continuousOn_const
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      IntervalIntegrable (fun s => ∑ j, f i j s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  unfold cost potential quadratic
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum hi]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (f := f i) (fun j _ => (hc i j).intervalIntegrable)]
  simp only [f,covariance,intervalIntegral.integral_mul_const]

def Formula (B : Cov n) (P : Measure Ω) (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) : Prop :=
  ∀ (T : ℝ≥0) (u : Coord n),
    P[fun x => Complex.exp (↑(∑ j, A T x j * u j) * Complex.I) | history Y T] =ᵐ[P]
      fun x => (Real.exp (-(quadratic (covariance B Y T x) u / 2)) : ℂ)

theorem ChartModel.formula [IsProbabilityMeasure P] {a : Coord n}
    (hp : ChartModel P ℱ U r B a) :
    Formula B P (massPath (rowPath U r)) (wind (rowPath U r)) := by
  intro T u
  let Y := massPath (rowPath U r)
  let A := wind (rowPath U r)
  have q := phase_tests hp u
  have g := discount_tests hp u
  have hy : ∀ t, 0 ≤ t → ∀ᵐ x ∂P, Simplex (Y t x) :=
    fun t _ => ae_of_all _ fun x => ⟨weights_mem (U t x) r,weights_sum (U t x) r⟩
  have hi : Match P Y (phase u A) (discount (cost B u Y)) u univ 0 := by
    intro k
    apply integral_congr_ae
    filter_upwards with x
    simp [basis,phase,A,wind_zero,mode,discount,version]
  have H := remove_weight q g hy hi (discount_past B u Y T)
  have he : (fun x => Complex.exp (↑(∑ j, A T x j * u j) * Complex.I)) = phase u A T := by
    funext x; simp [phase,mode]
  rw [he]
  refine H.trans ?_
  have i := hp.interior
  filter_upwards [cost_cont i B u,integrated i B u T.val_nonneg] with x hx hx'
  erw [discount_eq hx T.val_nonneg,hx']
  rfl

theorem matrix_formula [IsProbabilityMeasure P] (hp : MatrixProblem D P ℱ U)
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r))
    (hn : 2 ≤ n) (hv : InChart V r) (p : ContinuousFrame P ℱ U)
    (init : ∀ᵐ ω ∂P, U 0 ω = V) :
    Formula B P (massPath (rowPath U r)) (wind (rowPath U r)) := by
  exact (matrix_model hp h hn hv p init).formula

end FlagAreas.Gaussian
