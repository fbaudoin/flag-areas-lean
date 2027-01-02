module

public import FlagAreas.Joint.Masses
public import FlagAreas.Joint.Unbounded
public import FlagAreas.Polar.Manuscript

/-! Marginal generator formulas on C² tests by ignoring the angular component. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

theorem Joint.first (r : Fin n) (f : AffineSpace n → ℂ) (hf : ContDiff ℝ 2 f)
    (w : FullFlag n) (hw : w ∈ Normal.interior r) (a : Coord n) :
    Joint.displayed r (f ∘ Prod.fst) (Affine.coord r w) a =
      affineGenerator r f (Affine.coord r w) := by
  obtain ⟨V,rfl⟩ := flag_surjective w
  have hv := (Normal.in_chart V r).mp hw
  rw [Normal.coords_flag,← Joint.displayed_eq,
    ← Joint.generator_eq V r hv (hf.comp contDiff_fst).contDiffAt]
  exact horizontal_affine_generator V r hv hf.contDiffAt

theorem Normal.Diffusion.affine_test (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x = W) (hw : W ∈ Normal.interior r)
    (f : AffineSpace n → ℂ) (hf : ContDiff ℝ 2 f) :
    LocalTest P ℱ (fun t x => f (coordinates X r t x))
      (fun t x => affineGenerator r f (coordinates X r t x)) := by
  have hstart : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r := hi.mono fun _ h => h.symm ▸ hw
  obtain ⟨A,_,_,_,_,_,ha,hc,hs,_⟩ := Immersion.realize hn P.toProbabilityMeasure p hstart
  apply (Joint.cylindrical hn p hi hw hs.left (hc.mono fun _ h => h.continuousOn)
    ha (f ∘ Prod.fst) (hf.comp contDiff_fst)).congr
  filter_upwards [p.random_nonexit hstart] with x hx t ht
  exact ⟨rfl,Joint.first r f hf (X t x) (hx t ht) (A t x)⟩

/-- Twice the Jacobi operator at κ = (1/2,…,1/2). The off-diagonal
sum is over ordered pairs. -/
def Polar.massGenerator (f : Coord n → ℂ) (x : Coord n) : ℂ :=
  (∑ j, (↑(2 * x j * (1 - x j)) * D j (D j f) x +
    ↑(2 * (1 - (n : ℝ) * x j)) * D j f x)) +
  ∑ j, ∑ k ∈ Finset.univ.erase j, ↑(-2 * x j * x k) * D k (D j f) x

theorem Polar.mass_only (f : Coord n → ℂ) (x a : Coord n) :
    jointGenerator (fun y _ => f y) x a = massGenerator f x := by
  simp [jointGenerator,massGenerator,D]

theorem Normal.Diffusion.mass_test (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r)
    {z : Coord n} (hz : ∀ᵐ x ∂P, (X 0 x).weights r = z)
    (f : Coord n → ℂ) (hf : ∀ y, (∀ j, 0 < y j) → ContDiffAt ℝ 2 f y) :
    LocalTest P ℱ (fun t x => f (flagWeights X r t x))
      (fun t x => Polar.massGenerator f (flagWeights X r t x)) := by
  obtain ⟨A,_,_,_,_,hm,_,hc,hs,_⟩ := Immersion.realize hn P.toProbabilityMeasure p hi
  have g := (Gaussian.masses_and_areas hn p hi hz hs.left
    (hc.mono fun _ h => h.continuousOn) (fun t => hm t)).1
  apply (g (fun y _ => f y) (fun p h => (hf p.1 h).comp p contDiffAt_fst)).congr
  exact .of_forall fun _ _ _ => ⟨rfl,Polar.mass_only _ _ _⟩

end FlagAreas
