module

public import FlagAreas.StrongRadial.Cutoff

/-! Quadratic estimates for differences of radial drift and diffusion coefficients. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongRadial

open FlagAreas.Strong (Bound)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ 𝒢 : Filtration ℝ≥0 m} {X Y : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t T d R δ : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P] {c : Rates n}


variable {F G : Ω → ℝ} {a : ℝ}

omit [IsProbabilityMeasure P] in
theorem dominate (h : Bound P F R) (hm : Measurable G)
    (he : ∀ᵐ ω ∂P, |G ω| ≤ |F ω|) : Bound P G R := by
  have H := h.mem.mono hm.aestronglyMeasurable he
  refine ⟨H,(integral_mono_ae H.integrable_sq h.mem.integrable_sq ?_).trans h.le⟩
  filter_upwards [he] with ω hw
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2

omit [IsProbabilityMeasure P] in
theorem magnitude (h : Bound P F R) : Bound P (fun ω => |F ω|) R :=
  ⟨h.mem.norm,by simpa only [sq_abs] using h.le⟩

omit [IsProbabilityMeasure P] in
theorem scale (h : Bound P F R) (a : ℝ) : Bound P (fun ω => a * F ω) (a^2 * R) := by
  refine ⟨h.mem.const_mul a,?_⟩
  simp_rw [mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.le (sq_nonneg _)

def Estimate (P : Measure Ω) (X Y : ℝ → Ω → Coord n) (T d R : ℝ) :=
  ∀ (k : Fin n) t, t ∈ Icc 0 T →
    Bound P (fun ω => X t ω k - Y t ω k) (R * Real.exp (d*t))

def Seen (ℱ : Filtration ℝ≥0 m) (X : ℝ → Ω → Coord n) (T : ℝ) :=
  ∀ t, t ∈ Icc 0 T → Measurable[ℱ t.toNNReal] (X t)

@[fun_prop] theorem drift_cont (k : Fin n) : Continuous (drift k) := by unfold drift;fun_prop

omit [IsProbabilityMeasure P] in
theorem diffusion_bound (hδ : δ ∈ Ioc (0:ℝ) 1) (mx : Measurable (X s)) (my : Measurable (Y s))
    (h : Estimate P X Y T d R) (hs : s ∈ Icc 0 T) (k i j : Fin n) :
    Bound P (fun ω => coeff δ k i j (X s ω) - coeff δ k i j (Y s ω))
      (4 * lip δ ^ 2 * R * Real.exp (d*s)) := by
  have H := scale ((magnitude (h i s hs)).add (magnitude (h j s hs))) (lip δ)
  refine (dominate H (((coeff_cont δ k i j).measurable.comp mx).sub
    ((coeff_cont δ k i j).measurable.comp my)) ?_).mono (le_of_eq (by ring))
  exact .of_forall fun ω => (coeff_lip hδ _ _ k i j).trans (le_abs_self _)

omit [IsProbabilityMeasure P] in
theorem drift_bound (h : Estimate P X Y T d R) (hs : s ∈ Icc 0 T) (k : Fin n) :
    Bound P (fun ω => drift k (X s ω) - drift k (Y s ω))
      ((2 * n:ℝ)^2 * R * Real.exp (d*s)) := by
  have e : (fun ω => drift k (X s ω) - drift k (Y s ω)) =
      (fun ω => -(2 * n:ℝ) * (X s ω k - Y s ω k)) := by
    funext ω; unfold drift; ring
  rw [e]
  exact (scale (h k s hs) _).mono (le_of_eq (by ring))

end FlagAreas.StrongRadial
