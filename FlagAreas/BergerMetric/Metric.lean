module

public import FlagAreas.BergerMetric.Coordinates

/-! The smooth family of Berger metrics, parametrized by nonzero speeds. -/

open Filter Topology Set FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff Manifold RealInnerProductSpace

@[expose] public noncomputable section

namespace FlagAreas.BergerMetric

open Surface (E Sphere row)
open FlagAreas.Metric (dot)
variable {n : ℕ} [NeZero n] {b : ℝ}


local notation "I" => 𝓘(ℝ, Model n)
local notation "J" => 𝓘(ℝ, E n)

open Bundle ContinuousLinearMap


attribute [local instance] tanNormable

def berger (n : ℕ) [NeZero n] (hb : b ≠ 0) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Model n) ∞ (Model n) (fun x : Sphere n => Tangent x) :=
  Riemann.fromCoordinates (form b) (form_symm b) (form_pos hb) (form_bounded hb)
    (coordinates_smooth b)

@[instance_reducible] def bundle (n : ℕ) [NeZero n] (hb : b ≠ 0) :
    RiemannianBundle (fun x : Sphere n => Tangent x) :=
  ⟨(berger n hb).toRiemannianMetric⟩

theorem smooth (n : ℕ) [NeZero n] (hb : b ≠ 0) :
    letI := bundle n hb
    IsContMDiffRiemannianBundle 𝓘(ℝ, Model n) ∞ (Model n) (fun x : Sphere n => Tangent x) :=
  letI := bundle n hb
  ⟨form b,(berger n hb).contMDiff,fun _ _ _ => rfl⟩

theorem inner_eq (hb : b ≠ 0) (x : Sphere n) (v w : Tangent x) :
    letI := bundle n hb
    inner ℝ v w = Metric.metric b (row x.val) (velocity x v) (velocity x w) :=
  form_apply b x v w

end FlagAreas.BergerMetric
