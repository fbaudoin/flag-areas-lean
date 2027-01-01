module

public import FlagAreas.Lamperti.Radial

/-! The radial growth rate cancels the top-degree spherical decay. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry FlagAreas.Clock
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Lamperti

open FlagAreas.Euclidean
open scoped ComplexConjugate

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}
    {r t s a : ℝ} {z : Row n} {G : Ω → Pinned.Path n}

variable [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Row n} {U : Set Ω} {V : Set Γ}
    {L : Form n} {i j : ℕ}

def point (B : ℝ≥0 → Γ → ℝ) (r : ℝ) (G : Ω → Pinned.Path n)
    (s : ℝ) (w : Ω × Γ) : Row n := radius B r (speed n) s w.2 • (G w.1 s).1

def value (B : ℝ≥0 → Γ → ℝ) (r : ℝ) (G : Ω → Pinned.Path n)
    (L : Form n) (i j : ℕ) (s : ℝ) (w : Ω × Γ) := test L i j (point B r G s w)

def drift (B : ℝ≥0 → Γ → ℝ) (r : ℝ) (G : Ω → Pinned.Path n)
    (L : Form n) (i j : ℕ) (s : ℝ) (w : Ω × Γ) :=
  source L i j * value B r G L (i-1) (j-1) s w * ↑(radius B r (speed n) s w.2 ^ 2)

omit m k in
theorem value_eq (L : Form n) (i j : ℕ) (w : Ω × Γ) :
    value B r G L i j s w = test L i j (G w.1 s).1 * power B r (speed n) (i+j) s w.2 := by
  generalize he : radius B r (speed n) s w.2 = c
  have h (z : Row n) : L (c • z) = (c:ℂ) * L z := by
    rw [← Complex.coe_smul,map_smul,smul_eq_mul]
  simp only [value,point,power,he,test,h,map_mul,Complex.conj_ofReal,Complex.ofReal_pow,pow_add,mul_pow,Complex.ofReal_mul]
  ring

omit m k in
theorem drift_eq (L : Form n) (i j : ℕ) (w : Ω × Γ) :
    drift B r G L i j s w = source L i j *
      (test L (i-1) (j-1) (G w.1 s).1 * power B r (speed n) (i+j) s w.2) := by
  rw [drift,value_eq]
  cases i <;> cases j
  · simp [source]
  · simp [source]
  · simp [source]
  simp only [Nat.add_sub_cancel,power,Complex.ofReal_pow]
  rw [show ∀ i j : ℕ, (i+1)+(j+1) = i+j+2 from fun _ _ => by omega,pow_add]
  ring

theorem balance (n i j : ℕ) : decay n 1 i j = rate (speed n) (i+j) := by
  unfold decay rate Euclidean.speed
  push_cast
  ring

def factor (B : ℝ≥0 → Γ → ℝ) (Q : Measure Γ) (r a : ℝ) (d : ℕ) (V : Set Γ) (t : ℝ) :=
  ∫ y in V, power B r a d t y ∂Q

theorem factor_eq (h : Driver Q B) (r a : ℝ) (d : ℕ) (hs : 0 ≤ s)
    (hv : MeasurableSet[past B s.toNNReal] V) (ht : s ≤ t) :
    factor B Q r a d V t =
      ↑(exp (rate a d * (t-s))) * factor B Q r a d V s := by
  simp only [factor,power,integral_complex_ofReal,conditional_radius h r a d hs ht hv,
    Complex.ofReal_mul]

theorem factor_cont (h : Driver Q B) (r a : ℝ) (d : ℕ) (hs : 0 ≤ s)
    (hv : MeasurableSet[past B s.toNNReal] V) :
    ContinuousOn (factor B Q r a d V) (Ici s) :=
  (show Continuous (fun t => (↑(exp (rate a d * (t-s))) : ℂ) * factor B Q r a d V s)
    by fun_prop).continuousOn.congr fun _ ht => factor_eq h r a d hs hv ht

theorem factor_deriv (h : Driver Q B) (r a : ℝ) (d : ℕ) (hs : 0 ≤ s)
    (hv : MeasurableSet[past B s.toNNReal] V) (ht : s < t) :
    HasDerivAt (factor B Q r a d V) (↑(rate a d) * factor B Q r a d V t) t := by
  have H := (fun u (hu : s ≤ u) => factor_eq h r a d hs hv hu)
  rw [H t ht.le]
  refine HasDerivAt.congr_of_eventuallyEq ?_
    ((lt_mem_nhds ht).mono fun u hu => H u hu.le)
  convert ((((hasDerivAt_id' t).sub_const s).const_mul (rate a d)).exp.ofReal_comp).mul_const
    (factor B Q r a d V s) using 1
  push_cast
  ring

end FlagAreas.Lamperti
