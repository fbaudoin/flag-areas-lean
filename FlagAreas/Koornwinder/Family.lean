module

public import FlagAreas.Koornwinder.Integration

/-! The simplex Jacobi family in homogeneous coordinates, indexed by multi-indices. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Koornwinder

open FlagAreas.Jacobi

variable {n d m k : ℕ}

theorem degree_cons (τ : Index (n+1)) : degree τ = τ 0 + degree (rest τ) := by
  simp [degree,Fin.sum_univ_succ,rest]

theorem poly_rest {f : Coord n → ℝ} (h : Poly d f) :
    Poly d (fun x : Coord (n+1) => f (rest x)) := by
  induction h with
  | mon k hk =>
    let l : Index (n+1) := Fin.cons 0 k
    have he : (fun x : Coord (n+1) => power k (rest x)) = power l := by
      funext x
      simp [power,l,Fin.prod_univ_succ,rest]
    rw [he]
    exact Poly.mon l (by simpa [l,degree,Fin.sum_univ_succ] using hk)
  | add _ _ h g => exact h.add g
  | scale c _ h => exact h.scale c

def shift (u : Coord (n+2)) (l : ℕ) := last u + 2*l

theorem shift_pos (u : Coord (n+2)) (l : ℕ) : 0 < shift u l :=
  add_pos_of_pos_of_nonneg (last_pos u) (by positivity)

def raw : {n : ℕ} → Coord (n+1) → Index n → Coord (n+1) → ℝ
  | 0, _, _, _ => 1
  | _+1, u, τ, x =>
    homogeneous (first u) (shift u (degree (rest τ))) (τ 0) (x 0) (∑ j, rest x j) *
      raw (rest u) (rest τ) (rest x)

def normSq : {n : ℕ} → Coord (n+1) → Index n → ℝ
  | 0, _, _ => 1
  | _+1, u, τ =>
    sqNorm (first u) (shift u (degree (rest τ))) (τ 0) / beta (first u) (last u) *
      normSq (rest u) (rest τ)

theorem normSq_pos (u : Coord (n+1)) (τ : Index n) : 0 < normSq u τ := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih =>
    exact mul_pos (div_pos (sqNorm_pos (first_pos u) (shift_pos u _) _)
      (beta_pos (first_pos u) (last_pos u))) (ih _ _)

theorem raw_poly (u : Coord (n+1)) (τ : Index n) : Poly (degree τ) (raw u τ) := by
  induction n with
  | zero => exact Poly.const _
  | succ n ih =>
    rw [degree_cons]
    have h : Poly 1 (fun x : Coord (n+2) => ∑ j, rest x j) :=
      Poly.sum _ (fun j _ => Poly.coord j.succ)
    exact (homogeneous_poly (Poly.coord 0) h _ _ _).mul (poly_rest (ih (rest u) (rest τ)))

@[fun_prop] theorem raw_cont (u : Coord (n+1)) (τ : Index n) : Continuous (raw u τ) :=
  (raw_poly u τ).continuous

theorem raw_scale (u : Coord (n+1)) (τ : Index n) (x : Coord (n+1)) (c : ℝ) :
    raw u τ (c • x) = c ^ degree τ * raw u τ x := by
  induction n with
  | zero => simp [degree,raw]
  | succ n ih =>
    have he : rest (c • x) = c • rest x := rfl
    rw [raw,raw,he,ih,degree_cons,pow_add]
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,homogeneous_scale]
    ring

def line (u : Coord (n+2)) (τ : Index (n+1)) (z : ℝ) :=
  (1-z)^degree (rest τ) * jac (first u) (shift u (degree (rest τ))) (τ 0) z

theorem raw_split (u : Coord (n+2)) (τ : Index (n+1)) (z : ℝ)
    {x : Coord (n+1)} (hx : Simplex x) :
    raw u τ (splitPoint (z,x)) = line u τ z * raw (rest u) (rest τ) x := by
  have he : rest (splitPoint (z,x)) = (1-z) • x := by
    funext j
    simp [rest,splitPoint]
  rw [raw,he,raw_scale]
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hx.2,mul_one,
    splitPoint,Fin.cons_zero,line,jac]
  ring

def normalized (u : Coord (n+1)) (τ : Index n) (x : Coord (n+1)) :=
  raw u τ x / Real.sqrt (normSq u τ)

theorem normalized_poly (u : Coord (n+1)) (τ : Index n) :
    Poly (degree τ) (normalized u τ) := by
  unfold normalized
  simpa only [div_eq_inv_mul] using (raw_poly u τ).scale (Real.sqrt (normSq u τ))⁻¹

end FlagAreas.Koornwinder
