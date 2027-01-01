module

public import FlagAreas.Lamperti.Taylor
public import FlagAreas.Lamperti.Hit

/-! The compensated Taylor polynomials have mean-zero stopped increments. -/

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

variable {T : ℝ} {M : ℝ → Ω → ℂ} {ℱ : Filtration ℝ≥0 m}
    {U V : Ω → ℝ} {A : Set Ω} {N j : ℕ}

open Finset

theorem MeanZero.combine {ι : Type*} (I : Finset ι) (c : ι → ℂ)
    (F D : ι → ℝ → Ω → ℂ) (hc : ∀ i w, Continuous (fun t => D i t w))
    (h : ∀ i, MeanZero P (gain A U V (corrected (F i) (D i)))) :
    MeanZero P (gain A U V (corrected (fun t w => ∑ i ∈ I, c i * F i t w)
      (fun t w => ∑ i ∈ I, c i * D i t w))) := by
  let g (i : ι) := gain A U V (corrected (F i) (D i))
  have hi (i : ι) : Integrable (fun w => c i * g i w) P := (h i).1.const_mul _
  have he (t : ℝ) (w : Ω) : corrected (fun t w => ∑ i ∈ I, c i * F i t w)
      (fun t w => ∑ i ∈ I, c i * D i t w) t w = ∑ i ∈ I, c i * corrected (F i) (D i) t w := by
    unfold corrected
    rw [intervalIntegral.integral_finsetSum (f := fun i s => c i * D i s w)
      (fun i _ => (continuous_const.mul (hc i w)).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul,mul_sub,sum_sub_distrib]
  have e : gain A U V (corrected (fun t w => ∑ i ∈ I, c i * F i t w)
      (fun t w => ∑ i ∈ I, c i * D i t w)) = fun w => ∑ i ∈ I, c i * g i w := by
    funext w
    by_cases hw : w ∈ A <;> simp [g,gain,hw,he,mul_sub,sum_sub_distrib]
  rw [e]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact sum_eq_zero fun i _ => by rw [integral_const_mul,show ∫ w, g i w ∂P = 0 from (h i).2,mul_zero]

def force (B : ℝ≥0 → Γ → ℝ) (r : ℝ) (G : Ω → Pinned.Path n)
    (L : Form n) (f : Row n → ℂ) (s : ℝ) (w : Ω × Γ) :=
  symbol L * f (point B r G s w) * ↑(radius B r (speed n) s w.2 ^ 2)

def approx (B : ℝ≥0 → Γ → ℝ) (r : ℝ) (G : Ω → Pinned.Path n)
    (L : Form n) (N : ℕ) :=
  corrected (fun s w => poly (N+1) L (point B r G s w)) (force B r G L (poly N L))

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ℝ → Ω → Row n} {E : Set (Ω × Γ)} {R : ℝ}

def capped (B : ℝ≥0 → Γ → ℝ) (r a T R t : ℝ) (w : Ω × Γ) :=
  min t (stop B r a T R w.2)

theorem approx_zero (hn : 2 ≤ n) (p : Round P ℱ X G z) (h : Driver Q B)
    (r R : ℝ) (L : Form n) (hs : 0 ≤ s) (hst : s ≤ t)
    (ha : MeasurableSet[joint ℱ h.obs s.toNNReal] E) (N : ℕ) :
    MeanZero (P.prod Q) (gain E (capped B r (speed n) t R s) (capped B r (speed n) t R t)
      (approx B r G L N)) := by
  let C := capped (Ω := Ω) B r (speed n) t R
  have ht := hs.trans hst
  have H (i j : ℕ) : MeanZero (P.prod Q) (gain E (C s) (C t)
      (corrected (value B r G L i j) (drift B r G L i j))) := by
    have hu (w : Ω × Γ) : 0 ≤ C s w :=
      le_min hs (exit_mem ht (h.radius_cont _ _ w.2) R).1
    have hv (w : Ω × Γ) : C s w ≤ C t w := min_le_min_right _ hst
    have q := (fair p h r L i j).sample (dominated hn p h r L i j)
      (stop_active (t := t) h r (speed n) R ht ha) hu hv ht
    simpa only [C,capped,← min_assoc,min_eq_right hst,min_self] using! q
  have q := MeanZero.combine ((range (N+1)) ×ˢ (range (N+1)))
    (fun ij => coeff ij.1 * coeff ij.2)
    (fun ij => value B r G L ij.1 ij.2) (fun ij => drift B r G L ij.1 ij.2)
    (fun ij => drift_cont h r G L ij.1 ij.2) (fun ij => H ij.1 ij.2)
  simp only [sum_product,drift_sum] at q
  simp only [approx,poly_sum (N+1)]
  exact q

end FlagAreas.Lamperti
