module

public import FlagAreas.Normal.Problem
public import FlagAreas.Affine.Area

/-! Recover the explicit chart equation, including chart non-exit, from the global problem. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

theorem chart_test (r : Fin n) {g : AffineSpace n → ℂ}
    (hg : ContDiff ℝ 2 g) (hs : HasCompactSupport g) :
    ∃ (f : FullFlag n → ℂ) (h : Smooth f), ∀ W ∈ interior r,
      f W = g (Affine.coord r W) ∧ h.laplacian W / 2 = affineGenerator r g (Affine.coord r W) := by
  classical
  obtain ⟨F,hF,he,h0⟩ := affine_extension_zero r hg hs
  let f (W : FullFlag n) := if W ∈ interior r then g (Affine.coord r W) else 0
  have E (U : Frame n) : F U = f (flag U) := by
    unfold f
    rw [in_chart,coords_flag]
    split_ifs with h
    · exact he U h
    exact h0 U h
  have h : Smooth f := ⟨F,hF,E⟩
  refine ⟨f,h,fun W hw => ⟨by simp [f,hw],?_⟩⟩
  obtain ⟨U,rfl⟩ := flag_surjective W
  have hu := (in_chart U r).mp hw
  rw [coords_flag,h.lap_of_extension E,
    operator_on_chart r (G := fun M => g (ratios r M)) he direction_skew hu,
    unitary_affine_generator U r hu hg.contDiffAt]
  ring

theorem Diffusion.affine_of_interior (p : Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → X t x ∈ interior r) :
    FlagDiffusion P ℱ r X := by
  refine ⟨hi,fun t => (coords_meas r).comp (p.adapted t),?_,?_⟩
  · filter_upwards [hi,p.paths] with x hx hc
    exact (coords_cont r).comp hc fun t ht => hx t ht
  intro g hg hs
  obtain ⟨f,h,he⟩ := chart_test r hg hs
  exact (p.problem f h).congr (hi.mono fun _ hx t ht => he _ (hx t ht))

theorem Diffusion.affine [IsProbabilityMeasure P] (p : Diffusion P ℱ X)
    (hn : 2 ≤ n) (hw : W ∈ interior r) (init : ∀ᵐ x ∂P, X 0 x = W) :
    FlagDiffusion P ℱ r X :=
  p.affine_of_interior (p.nonexit hn hw init)

open Area PathArea

theorem area_limit (hn : 2 ≤ n) (P : ProbabilityMeasure Ω) (p : Diffusion P ℱ X)
    (hw : W ∈ interior r) (hi : ∀ᵐ x ∂(P : Measure Ω), X 0 x = W) :
    ∃ a : Selection n, let A := Affine.functional a r X
      (∀ t, Measurable (A t)) ∧ (∀ t : ℝ≥0, Measurable[ℱ t] (A t)) ∧
      (∀ᵐ x ∂(P : Measure Ω), Continuous (fun t => A t x)) ∧
      AllSums P r (flagCoordinates X r) A ∧
      Tendsto (fun t => P.map (fun x => t⁻¹ • A t x)) atTop (𝓝 (limitLaw n)) :=
  Affine.area_limit hn P (p.affine hn hw hi) hi

end FlagAreas.Normal
