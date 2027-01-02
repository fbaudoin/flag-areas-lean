module

public import FlagAreas.Driver.Coordinates
public import FlagAreas.Driver.Estimate
public import FlagAreas.Algebra.Bracket
public import FlagAreas.Joint.Random

/-! Section 3 of the manuscript. There are n+1 columns and n non-pivot rows.
Taking r = Fin.last n gives the row numbering in the manuscript. -/

open Filter Topology MeasureTheory Set ProbabilityTheory FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Manuscript

open Driver FlagAreas.Affine

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin (n+1)}
    {U : ℝ → Ω → Frame (n+1)} {V : Frame (n+1)}
    {X : ℝ → Ω → FullFlag (n+1)} {W : FullFlag (n+1)}

/-- Line 354. One family of independent Brownian paths drives every
entry of the matrix and every affine coordinate, with the same brackets. -/
theorem affine_sde (hn : 0 < n) (hv : InChart V r)
    (p : ContinuousFrame P ℱ U) (hp : MatrixProblem direction P ℱ U)
    (hi : ∀ᵐ ω ∂P, U 0 ω = V) :
    Normal.Diffusion P ℱ (projection U) ∧ Inside P U r ∧
    ∃ B, Solution P ℱ U B 1 (n+1 : ℕ) ∧
      iIndepFun (path B) P ∧ (∀ i, IsBrownianReal (component B i) P) ∧
      (∀ (i j : Fin (n+1)) (T : ℝ), 0 ≤ T → ∀ M : Mesh T,
        TendstoInMeasure P (Algebra.conjugateBracket B i j i j M) atTop (fun _ => 2 * (T : ℂ)) ∧
        TendstoInMeasure P (Algebra.bracket B i j i j M) atTop
          (fun _ => if i = j then -2 * (T : ℂ) else 0)) ∧
      ∀ (k : Fin n) (j : Fin (n+1)) (T : ℝ), 0 ≤ T → ∀ M : Mesh T,
        TendstoInMeasure P (entrySum r (r.succAbove k) j U B M) atTop
          (fun ω => small r (projection U T ω) (k,j) - small r (projection U 0 ω) (k,j)) := by
  obtain ⟨B,h,a,g⟩ := affine_entries (by omega) hv p hp hi
  refine ⟨Normal.project p hp (.inl rfl),a,B,h,h.drivers.full.1,h.drivers.full.2,
    fun i j _ ht M => Algebra.entry_brackets h.recover p hp i j ht M,?_⟩
  intro k j T ht M
  simp only [small,projection,Normal.coords_flag]
  exact g (r.succAbove k) j T ht M

def bracket (P : Measure Ω) (X : ℝ → Ω → FullFlag (n+1)) (r : Fin (n+1))
    (p q : Slots n) (C E : Variation.End) (F : Chart n → ℂ) : Prop :=
  ∀ T, 0 ≤ T → ∀ M : Mesh T,
    TendstoInMeasure P (Variation.bracket C E (fun s ω => small r (X s ω) p)
      (fun s ω => small r (X s ω) q) M) atTop
      (fun ω => ∫ s in (0:ℝ)..T, 2 * F (small r (X s ω)))

open Variation (direct conjugate)

/-- Line 380. All three brackets use the non-pivot coordinates. -/
theorem covariations (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r)
    (k b : Fin n) (j l : Fin (n+1)) :
    bracket P X r (k,j) (b,l) direct conjugate (fun w =>
      (if j = l then 1 else 0) * (1 + Complex.ofReal (radius w j)) *
        ((if k = b then 1 else 0) + w (k,j) * conj (w (b,j)))) ∧
    bracket P X r (k,j) (b,l) direct direct (fun w =>
      -(w (k,l) - w (k,j)) * (w (b,j) - w (b,l))) ∧
    bracket P X r (k,j) (b,l) conjugate conjugate (fun w =>
      -(conj (w (k,l)) - conj (w (k,j))) * (conj (w (b,j)) - conj (w (b,l)))) := by
  have H := Variation.affine_entries (by omega) p hi (r.succAbove k) j (r.succAbove b) l
    (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
  simp only [Fin.succAbove_right_injective.eq_iff,radius_omit] at H
  exact H

/-- Local martingale after subtracting the test value at time zero.
The uncentered process is a local martingale exactly when that value
is integrable. This distinction matters for a random initial flag. -/
def GeneratorTest (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (H L : ℝ → Ω → ℂ) :=
  LocalTest P ℱ (Patching.increment H) L ∧ (LocalTest P ℱ H L ↔ Integrable (H 0) P)

/-- Line 418. The generator is Δ/2. Local agreement on the image
suffices to compute Δ, independently of the extension. -/
theorem flag_laplacian (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r) :
    (∀ f : Chart n → ℂ, ContDiff ℝ 2 f →
      GeneratorTest P ℱ (fun t ω => f (small r (X t ω)))
        (fun t ω => laplacian f (small r (X t ω)) / 2)) ∧
    ∀ Y ∈ Normal.interior r, ∀ f g : Chart n → ℂ,
      ContDiffAt ℝ 2 f (small r Y) → ContDiffAt ℝ 2 g (small r Y) →
      (∀ᶠ z in 𝓝 (small r Y), ∀ Z ∈ Normal.interior r, small r Z = z → f z = g z) →
      laplacian f (small r Y) = laplacian g (small r Y) :=
  ⟨Affine.random_test hn p hi,fun _ hy _ _ => extension_independent hy⟩

/-- Line 464. Upper-triangular drivers are independent standard Brownian
motions. The mass generator includes the factor two in Jacobi time. -/
theorem radial (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r) :
    (∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ∀ j,
      (X t ω).weights r j = 1 / (1 + radius (small r (X t ω)) j)) ∧
    JacobiProcess.Radial P ℱ (fun t ω => JacobiProcess.massPoint r (X t ω))
      (JacobiProcess.shapes 0) ∧
    (∀ f : Coord (n+1) → ℂ,
      (∀ y, (∀ j, 0 < y j) → ContDiffAt ℝ 2 f y) →
      GeneratorTest P ℱ (fun t ω => f (flagWeights X r t ω))
        (fun t ω => Polar.massGenerator f (flagWeights X r t ω))) ∧
    ∃ Y : Noise (n+1) Ω, Brownian P ℱ Y (off (n+1)) ∧
      iIndepFun (fun i : Upper (n+1) => path Y i.val) P ∧
      (∀ i : Upper (n+1), IsBrownianReal (component Y i.val) P) ∧
      ∀ j T, 0 ≤ T → ∀ M : Mesh T,
        TendstoInMeasure P (Polar.radialSum r j X Y M) atTop
          (fun ω => (X T ω).weights r j - (X 0 ω).weights r j -
            ∫ s in (0:ℝ)..T, 2 * (1 - ((n+1:ℕ):ℝ) * (X s ω).weights r j)) := by
  obtain ⟨h,Y,b,g⟩ := Polar.prescribed_radial hn p hi
  exact ⟨(p.random_nonexit hi).mono (fun _ e t ht => mass_radius (e t ht)),h,
    Polar.random_test hn p hi,Y,b,b.upper.1,b.upper.2,g⟩

end FlagAreas.Manuscript
