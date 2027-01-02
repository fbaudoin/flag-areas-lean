module

public import FlagAreas.JacobiProcess.Speed
public import FlagAreas.Berger.Sphere

/-! The same radial dynamics for every Berger speed, including zero. -/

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
open SkewProduct (Regular eval)
open SimplexJacobi (generator raw_poly)
variable {v : Coord (n+1)}
open FlagAreas.Geometry
open scoped Matrix.Norms.Operator
variable {b : ℝ} {Z : ℝ → Ω → Row (n+1)}

def squareTest (f : Coord n → ℝ) (w : Row n) : ℂ := f (masses w)

theorem square_smooth {d : ℕ} {f : Coord n → ℝ} (hf : Poly d f) :
    ContDiff ℝ 2 (squareTest f) :=
  Complex.ofRealCLM.contDiff.comp ((poly_smooth hf).comp masses_smooth)

theorem square_op (b : ℝ) {d : ℕ} {f : Coord (n+1) → ℝ} (hf : Poly d f)
    {w : Row (n+1)} (hw : Berger.OnSphere w) :
    Berger.generator b (squareTest f) w = ↑(2 * generator (shapes 0) f (masses w)) := by
  obtain ⟨V,rfl⟩ := Berger.completion 0 hw
  have H := Berger.berger_data b 0 V
  rw [← Berger.row_generator b V 0 _ H (square_smooth hf).contDiffAt]
  let g (y : Coord (n+1)) := (f y:ℂ)
  have hc : ContDiffAt ℝ 2 (fun p : Coord (n+1) × Coord (n+1) => g p.1) (weights V 0,0) :=
    (Complex.ofRealCLM.contDiff.comp ((poly_smooth hf).comp contDiff_fst)).contDiffAt
  change squares (Berger.moving (Berger.basis b) V) V 0 0 (fun y _ => g y) = _
  rw [squares_radial _ V 0 0 g hc,H]
  exact (polar_radial _ (V 0) g 0).trans (poly_joint hf _ _)

def spherePoint (z : Point n) (w : Row (n+1)) := fixPoint z (masses w)

theorem sphere_val (z : Point n) {w : Row (n+1)} (hw : Berger.OnSphere w) :
    (spherePoint z w).val = masses w := by
  obtain ⟨V,rfl⟩ := Berger.completion 0 hw
  have H : Simplex (masses (V 0)) := ⟨weights_mem V 0,weights_sum V 0⟩
  simp [spherePoint,fixPoint,H]

omit [IsProbabilityMeasure P] in
theorem sphere_radial (h : Berger.Diffusion b P ℱ Z) (z : Point n) :
    Radial P ℱ (fun t ω => spherePoint z (Z t ω)) (shapes 0) := by
  refine ⟨?_,?_,?_⟩
  · intro a
    have H := h.observed a a.val_nonneg
    rw [Real.toNNReal_coe] at H
    exact (fix_meas z).comp (masses_smooth.continuous.measurable.comp H)
  · filter_upwards [h.paths] with ω hw
    apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    exact (masses_smooth.continuous.comp_continuousOn hw.1).congr fun t ht =>
      sphere_val z (hw.2 t ht)
  intro d f hf
  apply (h.tests _ (square_smooth hf)).congr
  filter_upwards [h.paths] with ω hw t ht
  simp [eval,obs,sphere_val z (hw.2 t ht),square_op b hf (hw.2 t ht),squareTest]

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 k} {Y : ℝ → Γ → Point n}

theorem sphere_path (h : Berger.Diffusion b P ℱ Z)
    (hi : ∀ᵐ ω ∂P, masses (Z 0 ω) = z.val)
    (q : Motion Q 𝒢 Y (shapes 0) z) (T : ℝ≥0) :
    P.map (clip T (massPath Z)) = Q.map (clip T (sped Y)) := by
  have H : ∀ᵐ ω ∂P, spherePoint z (Z 0 ω) = z := by
    filter_upwards [h.paths,hi] with ω hw he
    exact Subtype.ext ((sphere_val z (hw.2 0 le_rfl)).trans he)
  rw [← (sphere_radial h z).path_law H q T]
  apply Measure.map_congr
  filter_upwards [h.paths] with ω hw
  funext t
  exact (sphere_val z (hw.2 _ (min t T).val_nonneg)).symm

theorem sphere_stopping (h : Berger.Diffusion b P ℱ Z) (z : Point n)
    {τ : Ω → ℝ≥0} {A : Set Ω}
    (hτ : Normal.Known ℱ τ univ) (ha : Normal.Known ℱ τ A) (ht : 0 ≤ t) :
    (P.restrict A).map (fun ω => spherePoint z (Z (τ ω+t) ω)) =
      (((P.restrict A).map (fun ω => spherePoint z (Z (τ ω) ω))).compProd
        (kernel (shapes 0) z (2*t))).snd :=
  (sphere_radial h z).modes.strong_transition z hτ ha ht
end FlagAreas.JacobiProcess
