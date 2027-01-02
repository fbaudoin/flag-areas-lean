module

public import FlagAreas.JacobiProcess.Sphere

/-! Equality of the full radial path laws of flags and Berger spheres. -/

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
open scoped Matrix.Norms.Operator FlagAreas.Normal
variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 k} {Y : ℝ → Γ → Point n} {b : ℝ} {Z : ℝ → Γ → Row (n+1)}

theorem Radial.transitions (p : Radial P ℱ X u) (z : Point n) :
    Transitions P ℱ X (fun t => kernel u z (2*t)) :=
  ⟨p.adapted,fun _ _ ht _ ha => p.markov z ht ha⟩

omit [IsProbabilityMeasure Q] in
theorem Motion.fast (q : Motion Q 𝒢 Y u z) :
    Transitions Q (twice 𝒢) (fun t => Y (2*t)) (fun t => kernel u z (2*t)) := by
  constructor
  · intro a
    have H := q.adapted (2*a)
    rw [NNReal.coe_mul,NNReal.coe_ofNat] at H
    exact H
  intro a t ht A ha
  have H := q.markov (2*a) (2*t) (by push_cast;linarith) A ha
  rw [NNReal.coe_mul,NNReal.coe_ofNat,← mul_sub] at H
  exact H

theorem Radial.full_path (p : Radial P ℱ X u) (hi : ∀ᵐ ω ∂P, X 0 ω = z)
    (q : Motion Q 𝒢 Y u z) :
    P.map (trajectory X) = Q.map (trajectory (fun t => Y (2*t))) := by
  apply (p.transitions z).path_law q.fast
  rw [mul_zero,Measure.map_congr (show X 0 =ᵐ[P] fun _ => z from hi),
    Measure.map_congr (show Y 0 =ᵐ[Q] fun _ => z from q.start),
    Measure.map_const,Measure.map_const,measure_univ,measure_univ]

theorem flag_sphere {W : ℝ → Ω → FullFlag (n+1)} (p : Normal.Diffusion P ℱ W)
    (r : Fin (n+1)) (q : Berger.Diffusion b Q 𝒢 Z)
    (hi : P.map (fun ω => (W 0 ω).weights r) = Q.map (fun ω => masses (Z 0 ω))) :
    P.map (fun ω (a : ℝ≥0) => (W a ω).weights r) =
      Q.map (fun ω (a : ℝ≥0) => masses (Z a ω)) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  let z := massPoint r (W 0 ω₀)
  let U (t : ℝ) (ω : Ω) := massPoint r (W t ω)
  let V (t : ℝ) (ω : Γ) := spherePoint z (Z t ω)
  have hp := (flag_radial p r).transitions z
  have hq := (sphere_radial q z).transitions z
  have H : P.map (U 0) = Q.map (V 0) := by
    apply (MeasurableEmbedding.subtypeVal (simplex_meas (n := n+1))).map_injective
    erw [Measure.map_map measurable_subtypeVal (show Measurable (U 0) from hp.meas le_rfl),
      Measure.map_map measurable_subtypeVal (show Measurable (V 0) from hq.meas le_rfl)]
    apply hi.trans
    exact Measure.map_congr (q.paths.mono fun _ hw => (sphere_val z (hw.2 0 le_rfl)).symm)
  let F (w : ℝ≥0 → Point n) (a : ℝ≥0) := (w a).val
  have hm : Measurable F := Measurable.of_eval fun a => measurable_subtypeVal.comp (measurable_pi_apply a)
  have E := congrArg (Measure.map F) (hp.path_law hq H)
  rw [Measure.map_map hm (trajectory_meas hp),Measure.map_map hm (trajectory_meas hq)] at E
  refine E.trans (Measure.map_congr ?_)
  filter_upwards [q.paths] with ω hw
  funext a
  exact sphere_val z (hw.2 _ a.val_nonneg)

end FlagAreas.JacobiProcess
