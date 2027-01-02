module

public import FlagAreas.Affine.Omit

/-! Section 3.2 in the chart with n rows and n+1 columns. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Affine

open Wirtinger

variable {n : ℕ} {r : Fin (n+1)} {W : FullFlag (n+1)}

def small (r : Fin (n+1)) (W : FullFlag (n+1)) := omitRow r (coord r W)

def radius (w : Chart n) (j : Fin (n+1)) := ∑ i, ‖w (i,j)‖^2

theorem pivot_one (h : W ∈ Normal.interior r) (j : Fin (n+1)) :
    coord r W (r,j) = 1 := by
  obtain ⟨U,rfl⟩ := flag_surjective W
  rw [Normal.coords_flag]
  exact pivot U r ((Normal.in_chart U r).mp h) j

theorem mass_radius (h : W ∈ Normal.interior r) (j : Fin (n+1)) :
    W.weights r j = 1 / (1 + radius (small r W) j) := by
  obtain ⟨U,rfl⟩ := flag_surjective W
  rw [flag_weights,weight_radius U r ((Normal.in_chart U r).mp h),radius,small,
    ← radius_omit,Normal.coords_flag]
  rfl

/-- Both pure terms vanish when the columns agree. The mixed term is
supported on equal columns. The three coefficients in Δ are 4, −2 and −2. -/
def laplacian (f : Chart n → ℂ) (w : Chart n) : ℂ :=
  let H := fderiv ℝ (fderiv ℝ f) w
  ∑ p, ∑ q,
    let a := (w (p.1,q.2) - w p) * (w (q.1,p.2) - w q)
    let b := if p.2 = q.2 then (1 + ↑(radius w p.2)) *
      ((if p.1 = q.1 then 1 else 0) + w p * conj (w q)) else 0
    4 * b * db (firstZ H p) q - 2 * a * dz (firstZ H p) q -
      2 * conj a * db (firstB H p) q

theorem laplacian_eq {f : Chart n → ℂ} {z : AffineSpace (n+1)}
    (hp : ∀ j, z (r,j) = 1) (hf : ContDiffAt ℝ 2 f (omitRow r z)) :
    2 * affineGenerator r (f ∘ omitRow r) z = laplacian f (omitRow r z) := by
  unfold affineGenerator laplacian
  dsimp only
  rw [sum_slots r]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sum_slots r]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      obtain ⟨h₁,h₂,h₃⟩ := omit_hessian r hf p q
      rw [h₁,h₂,h₃,mixed_omit]
      simp only [pureCoeff,radius,omit_apply,slot,map_neg,map_mul]
      ring
    · intro j
      simp [pureCoeff,mixedCoeff,hp]
  · intro j
    simp [pureCoeff,mixedCoeff,hp]

theorem from_matrix {V : Frame (n+1)} (hv : InChart V r)
    {f : Chart n → ℂ} (hf : ContDiffAt ℝ 2 f (small r (flag V))) :
    laplacian f (small r (flag V)) =
      2 * matrixOperator direction (fun M => f (omitRow r (ratios r M))) V := by
  rw [small,← laplacian_eq (pivot_one ((Normal.in_chart V r).mpr hv)) hf,Normal.coords_flag]
  rw [small,Normal.coords_flag] at hf
  exact congrArg (2 * ·) (unitary_affine_generator V r hv
    (hf.comp _ (omitRow r).contDiff.contDiffAt)).symm

/-- Only agreement on the local chart image is needed. Neither extension
needs to be defined by a globally smooth function on the flag manifold. -/
theorem extension_independent (hw : W ∈ Normal.interior r) {f g : Chart n → ℂ}
    (hf : ContDiffAt ℝ 2 f (small r W)) (hg : ContDiffAt ℝ 2 g (small r W))
    (he : ∀ᶠ z in 𝓝 (small r W), ∀ Y ∈ Normal.interior r, small r Y = z → f z = g z) :
    laplacian f (small r W) = laplacian g (small r W) := by
  obtain ⟨V,rfl⟩ := flag_surjective W
  have hv := (Normal.in_chart V r).mp hw
  rw [from_matrix hv hf,from_matrix hv hg]
  rw [small,Normal.coords_flag] at he
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    ((omitRow r).continuous.continuousAt.eventually he)
  congr 1
  apply local_operator (z := ratios r V) (δ := δ) _ hv (by simpa using hδ)
  intro U hu hd
  exact h hd (flag U) ((Normal.in_chart U r).mpr hu) (by rw [small,Normal.coords_flag])

theorem intrinsic {f : FullFlag (n+1) → ℂ} (h : Normal.Smooth f)
    (hw : W ∈ Normal.interior r) {g : Chart n → ℂ}
    (hg : ContDiffAt ℝ 2 g (small r W))
    (he : ∀ᶠ z in 𝓝 (small r W), ∀ Y ∈ Normal.interior r, small r Y = z → f Y = g z) :
    h.laplacian W = laplacian g (small r W) := by
  rw [small,← laplacian_eq (pivot_one hw) hg]
  unfold small at hg he
  apply h.affine_laplacian hw (hg.comp (coord r W) (omitRow r).contDiff.contDiffAt)
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp
    ((omitRow r).continuous.continuousAt.eventually he)
  exact ⟨δ,hδ,fun Y hy hd => H hd Y hy rfl⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → FullFlag (n+1)}

theorem small_test (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω = W) (hw : W ∈ Normal.interior r)
    (f : Chart n → ℂ) (hf : ContDiff ℝ 2 f) :
    LocalTest P ℱ (fun t ω => f (small r (X t ω)))
      (fun t ω => laplacian f (small r (X t ω)) / 2) := by
  apply (p.affine_test (by omega) hi hw _ (hf.comp (omitRow r).contDiff)).congr
  filter_upwards [p.random_nonexit (hi.mono fun _ h => h.symm ▸ hw)] with ω e t ht
  refine ⟨rfl,?_⟩
  rw [small,← laplacian_eq (pivot_one (e t ht)) hf.contDiffAt,mul_div_cancel_left₀ _ two_ne_zero]
  rfl

end FlagAreas.Affine
