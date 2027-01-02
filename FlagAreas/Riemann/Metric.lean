module

public import FlagAreas.Riemann.Coordinates

/-! The smooth normal homogeneous metric on the flag manifold. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold

@[expose] public noncomputable section

namespace FlagAreas.Riemann

open FlagAreas.Normal FlagAreas.Atlas
variable {n : ℕ} {A B : Mat n} {U V : Frame n} {W : FullFlag n} {x : Space n}

attribute [local instance high] matrixTopology

open Bundle ContinuousLinearMap
attribute [local instance] tanNormable
local notation "I" => 𝓘(ℝ, Space n)
local notation "J" => 𝓘(ℝ, Mat n)


def fromCoordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (G : ∀ W : M, TangentSpace 𝓘(ℝ, E) W →L[ℝ] TangentSpace 𝓘(ℝ, E) W →L[ℝ] ℝ)
    (hs : ∀ W v w, G W v w = G W w v)
    (hp : ∀ W v, v ≠ 0 → 0 < G W v v)
    (hb : ∀ W, Bornology.IsVonNBounded ℝ {v | G W v v < 1})
    (hc : ∀ W : M, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun V => inCoordinates E (TangentSpace 𝓘(ℝ, E)) (E →L[ℝ] ℝ)
        (fun Y : M => TangentSpace 𝓘(ℝ, E) Y →L[ℝ] ℝ) W V W V (G V)) W) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun W : M => TangentSpace 𝓘(ℝ, E) W) where
  inner := G
  symm := hs
  pos := hp
  isVonNBounded := hb
  contMDiff := by
    intro W
    apply (contMDiffAt_hom_bundle (E₁ := TangentSpace 𝓘(ℝ, E))
      (E₂ := fun Y : M => TangentSpace 𝓘(ℝ, E) Y →L[ℝ] ℝ)
      (F₁ := E) (F₂ := E →L[ℝ] ℝ) _).mpr
    exact ⟨contMDiffAt_id,hc W⟩

def normalMetric (n : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Space n) ∞ (Space n) (fun W : FullFlag n => Tangent W) :=
  fromCoordinates form form_symm form_pos form_bounded coordinates_smooth

scoped instance normalBundle (n : ℕ) :
    RiemannianBundle (fun W : FullFlag n => Tangent W) :=
  ⟨(normalMetric n).toRiemannianMetric⟩

scoped instance smoothBundle (n : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Space n) ∞ (Space n) (fun W : FullFlag n => Tangent W) :=
  ⟨form,(normalMetric n).contMDiff,fun _ _ _ => rfl⟩

theorem inner_eq (W : FullFlag n) (v w : Tangent W) :
    inner ℝ v w = pairing W v w := form_apply W v w


scoped instance continuousBundle (n : ℕ) :
    IsContinuousRiemannianBundle (Space n) (fun W : FullFlag n => Tangent W) :=
  ⟨form,(normalMetric n).contMDiff.continuous,fun _ _ _ => rfl⟩

scoped instance flagDistance (n : ℕ) : EMetricSpace (FullFlag n) :=
  EMetricSpace.ofRiemannianMetric 𝓘(ℝ, Space n) (FullFlag n)

scoped instance flagRiemannian (n : ℕ) :
    IsRiemannianManifold 𝓘(ℝ, Space n) (FullFlag n) :=
  ⟨fun _ _ => rfl⟩

theorem integration_by_parts {u v : FullFlag n → ℝ}
    (h : Smooth (fun W => (u W : ℂ))) (k : Smooth (fun W => (v W : ℂ))) :
    (∫ W, (u W : ℂ) * k.laplacian W ∂Normal.volume n) =
      -(∫ W, (inner ℝ (grad h W) (grad k W) : ℂ) ∂Normal.volume n) := by
  simp_rw [inner_eq]
  exact Atlas.green h k

end FlagAreas.Riemann
