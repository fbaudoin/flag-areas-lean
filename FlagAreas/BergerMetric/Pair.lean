module

public import FlagAreas.BergerMetric.Scale
public import FlagAreas.Riemann.Metric

/-! Pullback of the round metric by the scaled differential. -/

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


section
variable {F : Type} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsNormableSpace ℝ F]

def pull (L : F →L[ℝ] E n) : F →L[ℝ] F →L[ℝ] ℝ :=
  ((compL ℝ F (E n) ℝ).flip L).comp ((innerSL ℝ).comp L)

omit [NeZero n] in
theorem pull_apply (L : F →L[ℝ] E n) (v w : F) :
    pull L v w = inner ℝ (L v) (L w) := rfl
end

omit [NeZero n] in
theorem pull_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ContDiff ℝ ω (pull (F := F) (n := n)) := by
  unfold pull
  exact ((compL ℝ F (E n) ℝ).flip.contDiff).clm_comp
    (contDiff_const.clm_comp contDiff_id)

local instance tanNormable (x : Sphere n) : IsNormableSpace ℝ (Tangent x) :=
  instIsNormableSpaceTangentSpace I x

def scaled (b : ℝ) (x : Sphere n) : Tangent x →L[ℝ] E n :=
  (scale b x.val).comp (mvfderiv I (fun z : Sphere n => (z : E n)) x)

def form (b : ℝ) (x : Sphere n) := pull (scaled b x)

theorem form_apply (b : ℝ) (x : Sphere n) (v w : Tangent x) :
    form b x v w = Metric.metric b (row x.val) (velocity x v) (velocity x w) :=
  scale_inner b x _ _

theorem form_symm (b : ℝ) (x : Sphere n) (v w : Tangent x) :
    form b x v w = form b x w v := by
  simp only [form,pull_apply]
  exact real_inner_comm _ _

theorem form_pos (hb : b ≠ 0) (x : Sphere n) (v : Tangent x) (hv : v ≠ 0) : 0 < form b x v v := by
  rw [form_apply]
  exact Metric.positive hb (sphere x) ((map_ne_zero_iff _ (injective x)).mpr hv)

theorem form_bounded (hb : b ≠ 0) (x : Sphere n) :
    Bornology.IsVonNBounded ℝ {v : Tangent x | form b x v v < 1} := by
  let L := (scaled b x).toLinearMap
  have H : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    by_contra he
    have hp := form_pos hb x v he
    change scaled b x v = 0 at hv
    simp [form,pull_apply,hv] at hp
  let R := L.leftInverse.toContinuousLinearMap
  have G : Bornology.IsVonNBounded ℝ (Metric.closedBall (0 : E n) 1) :=
    (NormedSpace.isVonNBounded_iff ℝ).mpr Metric.isBounded_closedBall
  refine (G.image R).subset ?_
  intro v hv
  refine ⟨scaled b x v,?_,LinearMap.leftInverse_apply_of_inj H v⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  change inner ℝ (scaled b x v) (scaled b x v) < 1 at hv
  rw [real_inner_self_eq_norm_sq] at hv
  nlinarith

end FlagAreas.BergerMetric
