module

public import FlagAreas.Unitary.Tangent

/-! Geodesics for the induced half-trace metric via normal acceleration. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped Matrix.Norms.Operator ComplexConjugate ContDiff FlagAreas.Normal FlagAreas.Atlas Manifold

@[expose] public noncomputable section

namespace FlagAreas.Unitary

variable {n : ℕ} {A B : Mat n} {U V : Frame n}
open Atlas (straighten patch straighten_skew straighten_smooth straighten_deriv
  patch_apply straighten_zero inverse_smooth inverse_zero origin_target origin)

variable {x : Lie n}

local notation "I" => 𝓘(ℝ, Lie n)
local notation "J" => 𝓘(ℝ, Mat n)
attribute [local instance high] Riemann.matrixTopology

variable {γ : ℝ → Frame n} {t : ℝ}


def rate (γ : ℝ → Frame n) (t : ℝ) :=
  (γ t : Mat n)ᴴ * deriv (matrix ∘ γ) t

/-- For the induced metric, the ambient acceleration is orthogonal to the tangent space. -/
structure Geodesic (γ : ℝ → Frame n) : Prop where
  regular : Differentiable ℝ (matrix ∘ γ)
  twice : Differentiable ℝ (deriv (matrix ∘ γ))
  normal : ∀ t (v : Tangent (γ t)),
    ((velocity (γ t) v)ᴴ * deriv (deriv (matrix ∘ γ)) t).trace.re = 0

theorem adj_deriv {f : ℝ → Mat n} (h : HasDerivAt f A t) :
    HasDerivAt (fun s => (f s)ᴴ) Aᴴ t :=
  (Riemann.adjoint n).hasFDerivAt.comp_hasDerivAt t h

theorem rate_skew (h : DifferentiableAt ℝ (matrix ∘ γ) t) : Skew (rate γ t) := by
  have H := (adj_deriv h.hasDerivAt).mul h.hasDerivAt
  have F : ((fun s => ((matrix ∘ γ) s)ᴴ) * (matrix ∘ γ)) = fun _ => 1 :=
    funext fun s => (γ s).property.1
  rw [F] at H
  have G := H.unique (hasDerivAt_const t (1 : Mat n))
  unfold Skew rate
  rw [conjTranspose_mul,conjTranspose_conjTranspose]
  exact eq_neg_of_add_eq_zero_left G

theorem velocity_rate (γ : ℝ → Frame n) (t : ℝ) :
    (γ t : Mat n) * rate γ t = deriv (matrix ∘ γ) t := by
  rw [rate,← mul_assoc,show (γ t : Mat n) * (γ t : Mat n)ᴴ = 1 from (γ t).property.2,one_mul]


theorem Geodesic.rate_deriv (h : Geodesic γ) (t : ℝ) :
    HasDerivAt (rate γ) ((deriv (matrix ∘ γ) t)ᴴ * deriv (matrix ∘ γ) t +
      (γ t : Mat n)ᴴ * deriv (deriv (matrix ∘ γ)) t) t :=
  (adj_deriv (h.regular t).hasDerivAt).mul (h.twice t).hasDerivAt

theorem Geodesic.skew_deriv (h : Geodesic γ) (t : ℝ) : Skew (deriv (rate γ) t) := by
  have H := (h.rate_deriv t).differentiableAt.hasDerivAt
  have G := adj_deriv H
  rw [show (fun s => (rate γ s)ᴴ) = -(rate γ) from funext fun s => rate_skew (h.regular s)] at G
  exact G.unique H.neg

theorem skew_normal (ha : Skew A) (hb : Bᴴ = B) : (Aᴴ * B).trace.re = 0 := by
  have h := congrArg Complex.re (Matrix.trace_conjTranspose (A * B))
  rw [conjTranspose_mul,hb,show Aᴴ = -A from ha,mul_neg,trace_neg,trace_mul_comm] at h
  simp at h
  rw [show Aᴴ = -A from ha,neg_mul,trace_neg,Complex.neg_re]
  linarith


theorem Geodesic.rate_zero (h : Geodesic γ) (t : ℝ) : deriv (rate γ) t = 0 := by
  let x : Lie n := ⟨deriv (rate γ) t,h.skew_deriv t⟩
  let v := (body (γ t)).symm x
  have E : (body (γ t) v : Mat n) = deriv (rate γ) t := by
    unfold v
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have H := h.normal t v
  rw [velocity_eq,E,conjTranspose_mul,mul_assoc] at H
  have G : ((deriv (rate γ) t)ᴴ * deriv (rate γ) t).trace.re = 0 := by
    conv_lhs => arg 1; arg 1; rhs; rw [(h.rate_deriv t).deriv]
    rw [mul_add,trace_add,Complex.add_re,skew_normal (h.skew_deriv t) (by simp),H,zero_add]
  by_contra hv
  have hn : v ≠ 0 := by
    intro he
    rw [he,map_zero] at E
    exact hv E.symm
  have hp := positive _ _ hn
  rw [pairing,E,metric] at hp
  rw [show (deriv (rate γ) t)ᴴ = -deriv (rate γ) t from h.skew_deriv t,
    neg_mul,trace_neg,Complex.neg_re] at G
  linarith

theorem Geodesic.constant (h : Geodesic γ) (s t : ℝ) : rate γ s = rate γ t :=
  is_const_of_deriv_eq_zero (fun r => (h.rate_deriv r).differentiableAt) h.rate_zero s t


theorem Geodesic.solution (h : Geodesic γ) (t : ℝ) :
    (γ t : Mat n) = flow (γ 0) (rate γ 0) t := by
  let F := flow (γ 0) (rate γ 0)
  have hk := rate_skew (h.regular 0)
  have H (s : ℝ) : HasDerivAt (fun r => (γ r : Mat n) * (F r)ᴴ) 0 s := by
    have H := (h.regular s).hasDerivAt.mul (adj_deriv (flow_deriv (γ 0) (rate γ 0) s))
    rw [← velocity_rate γ s,h.constant s 0,conjTranspose_mul,
      show (rate γ 0)ᴴ = -rate γ 0 from hk,neg_mul,mul_neg,← mul_assoc,Function.comp_apply,matrix,add_neg_cancel] at H
    exact H
  have E := is_const_of_deriv_eq_zero (fun s => (H s).differentiableAt)
    (fun s => (H s).deriv) t 0
  have G : (F t)ᴴ * F t = 1 := (flow_unitary (γ 0) hk t).1
  have Z : F 0 = (γ 0 : Mat n) := flow_zero _ _
  have P : (γ 0 : Mat n) * (γ 0 : Mat n)ᴴ = 1 := (γ 0).property.2
  change (γ t : Mat n) * (F t)ᴴ = (γ 0 : Mat n) * (F 0)ᴴ at E
  rw [Z,P] at E
  have D := congrArg (fun M => M * F t) E
  simpa only [mul_assoc,G,mul_one,one_mul] using D


def exponential (U : Frame n) (x : Lie n) (t : ℝ) : Frame n :=
  ⟨flow U x t,flow_unitary U (skew_val x) t⟩

@[simp] theorem exponential_zero (U : Frame n) (x : Lie n) : exponential U x 0 = U :=
  Subtype.ext (flow_zero U x)

theorem exponential_deriv (U : Frame n) (x : Lie n) :
    deriv (matrix ∘ exponential U x) = fun t => flow U x t * (x : Mat n) :=
  funext fun t => (flow_deriv U x t).deriv

theorem geodesic_exp (U : Frame n) (x : Lie n) : Geodesic (exponential U x) := by
  refine ⟨fun t => (flow_deriv U x t).differentiableAt,?_,?_⟩
  · rw [exponential_deriv]
    exact fun t => ((flow_deriv U x t).mul_const (x : Mat n)).differentiableAt
  · intro t v
    rw [velocity_eq,exponential_deriv,((flow_deriv U x t).mul_const (x : Mat n)).deriv]
    have hu : (flow U x t)ᴴ * flow U x t = 1 := (flow_unitary U (skew_val x) t).1
    change (((flow U x t) * (body _ v : Mat n))ᴴ * _).trace.re = _
    rw [conjTranspose_mul,mul_assoc,mul_assoc (flow U x t),← mul_assoc (flow U x t)ᴴ,hu,one_mul]
    exact skew_normal (skew_val _) (by rw [conjTranspose_mul,
      show (x : Mat n)ᴴ = -(x : Mat n) from skew_val x,neg_mul_neg])

end FlagAreas.Unitary
