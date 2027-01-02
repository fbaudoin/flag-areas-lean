module

public import FlagAreas.BergerMetric.Weak

/-! Existence and uniqueness of continuous representatives for the weak Laplacian. -/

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

variable {f : Sphere n → ℝ} {F : Row n → ℝ}

attribute [local instance] tanNormable
open MeasureTheory
variable {g : Sphere n → ℝ} {G L : Row n → ℝ}


omit [NeZero n] in
theorem continuous_extension {l : Sphere n → ℝ} (h : Continuous l) :
    ∃ L : Row n → ℝ, Continuous L ∧ L ∘ position = l := by
  obtain ⟨G,hG⟩ := ContinuousMap.exists_restrict_eq (show IsClosed (Sphere n) from
    _root_.Metric.isClosed_sphere) (⟨l,h⟩ : C(Sphere n,ℝ))
  refine ⟨G ∘ (coords n).symm,G.continuous.comp (coords n).symm.continuous,?_⟩
  funext x
  change G ((coords n).symm (coords n x.val)) = l x
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact DFunLike.congr_fun hG x

theorem weak_lap (hb : b ≠ 0) (k : ContMDiff I 𝓘(ℝ, ℝ) 2 g)
    (hG : ContDiff ℝ 2 G) (eG : ∀ x, G (position x) = g x) :
    Weak hb k (Metric.laplacian b G ∘ position) :=
  (weak_iff hb k hG eG (Metric.lap_cont b hG)).mpr
    ⟨Metric.lap_cont b hG,fun _ hF => Metric.weak (NeZero.pos n) hb hF hG⟩

theorem unique (hb : b ≠ 0) (k : ContMDiff I 𝓘(ℝ, ℝ) 2 g)
    (hG : ContDiff ℝ 2 G) (eG : ∀ x, G (position x) = g x)
    {l : Sphere n → ℝ} (h : Weak hb k l) : l = Metric.laplacian b G ∘ position := by
  obtain ⟨L,hL,rfl⟩ := continuous_extension h.1
  have H := (weak_iff hb k hG eG hL).mp h
  exact funext fun x => Metric.unique (NeZero.pos n) hb hG H (sphere x)

theorem exists_unique (hb : b ≠ 0) (k : ContMDiff I 𝓘(ℝ, ℝ) 2 g) :
    ∃! l, Weak hb k l := by
  obtain ⟨G,hG,eG⟩ := extension k
  exact ⟨_,weak_lap hb k hG eG,fun _ h => unique hb k hG eG h⟩

end FlagAreas.BergerMetric
