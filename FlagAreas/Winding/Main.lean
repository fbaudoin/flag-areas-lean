module

public import FlagAreas.Winding.Density

/-! The two conditioning statements of §5, including a continuous winding density. -/

open Filter Topology MeasureTheory Set FlagAreas.Endpoint FlagAreas.Dirichlet
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Winding

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Coord n} {Z : Ω → State n} {x y : Coord n} {t b ε : ℝ}
    {F : State n → Coord n → ℂ}

open ProbabilityTheory Inversion

open Geometry Construction

def HasDensity (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Coord n) (Z : Ω → State n)
    (F : State n → Coord n → ℂ) : Prop :=
  ContinuousOn (fun z : Coord n × State n => pdf F z.1 z.2) {z | inside z.1} ∧
  (∀ y, inside y → ∀ z, 0 ≤ pdf F y z) ∧
  ∀ᵐ ω ∂P, condDistrib Z X P (X ω) =
    volume.withDensity (fun z => ENNReal.ofReal (pdf F (X ω) z))

/-- The nonzero-speed winding density and path-conditioned Gaussian law,
from a prescribed sphere point with no zero entries. -/
theorem sphere_density (hn : 2 ≤ n) (hb : b ≠ 0) (z : Row n)
    (hz : Berger.OnSphere z) (hne : ∀ j, z j ≠ 0) :
    ∃ (P : ProbabilityMeasure (Sample n))
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Sample n)))
      (Z : ℝ → Sample n → Row n),
      let Y := massPath Z
      let A := wind Z
      Berger.Diffusion b P ℱ Z ∧
      (∀ᵐ ω ∂(P : Measure _), Z 0 ω = z ∧
        ContinuousOn (fun s => A s ω) (Ici 0) ∧
        ∀ s, 0 ≤ s → ∀ j, Z s ω j ≠ 0 ∧
          (‖Z s ω j‖ : ℂ) * Complex.exp (↑(Complex.arg (z j) + A s ω j) * Complex.I) = Z s ω j) ∧
      Gaussian.Conditional (berger b) P Y A ∧
      (∀ T : ℝ≥0, 0 < T → ∃ F,
        Exact b T (masses z) (marginal P Y) F ∧ Estimate P (Y T) (A T) F b T ∧
        HasDensity P (Y T) (A T) F) ∧
      Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  let r : Fin n := ⟨0,by omega⟩
  obtain ⟨V,rfl⟩ := Berger.completion r hz
  have hv : InChart V r := hne
  have : NeZero n := ⟨by omega⟩
  obtain ⟨P,U,p,hi⟩ := Berger.solution b V
  refine ⟨P,_,rowPath U r,p.diffusion r,?_,conditional p hn hv hi,?_,p.limit P hn hv hi⟩
  · filter_upwards [hi,(p.interior hn hv hi).paths,p.nonexit hn hv hi,p.log_paths hn hv hi]
      with ω h₀ hc hne' hl
    refine ⟨by rw [rowPath,h₀],hc.2.1,fun s hs j => ⟨hne' s hs j,?_⟩⟩
    have he := congrFun (hl.2 s hs) j
    simpa only [rowExp,logState,initialAngles,Complex.exp_add,← Complex.ofReal_exp,
      rowPath,Real.exp_log (norm_pos_iff.mpr (hne' s hs j))] using he
  · intro T ht
    obtain ⟨F,hF,g⟩ := estimate p hn hv hi ht
    exact ⟨F,hF,g,g.continuous hb ht,fun _ hy => g.nonneg hb ht hy,
      (g.density hb ht).mono fun _ h => h.1⟩

end FlagAreas.Winding
