module

public import FlagAreas.SimplexJacobi.Integration
public import FlagAreas.Koornwinder.Reconstruction
public import FlagAreas.Koornwinder.Constant

/-! Homogeneous Koornwinder polynomials for arbitrary positive shape parameters. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}


open FlagAreas.Koornwinder (join join_zero rest_join indices mem_indices sum_indices
  power_split exists_split coord_ext shift_pair constant_step)
def shift (u : Shape (n+2)) (l : ℕ) := last u + 2*l

theorem shift_pos (u : Shape (n+2)) (l : ℕ) : 0 < shift u l :=
  add_pos_of_pos_of_nonneg (last_pos u) (by positivity)

def raw : {n : ℕ} → Shape (n+1) → Index n → Coord (n+1) → ℝ
  | 0, _, _, _ => 1
  | _+1, u, τ, x =>
    homogeneous (first u) (shift u (degree (rest τ))) (τ 0) (x 0) (∑ j, rest x j) *
      raw (rest u) (rest τ) (rest x)

def normSq : {n : ℕ} → Shape (n+1) → Index n → ℝ
  | 0, _, _ => 1
  | _+1, u, τ =>
    sqNorm (first u) (shift u (degree (rest τ))) (τ 0) / beta (first u) (last u) *
      normSq (rest u) (rest τ)

theorem normSq_pos (u : Shape (n+1)) (τ : Index n) : 0 < normSq u τ := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih =>
    exact mul_pos (div_pos (sqNorm_pos (first_pos u) (shift_pos u _) _)
      (beta_pos (first_pos u) (last_pos u))) (ih _ _)

theorem raw_poly (u : Shape (n+1)) (τ : Index n) : Poly (degree τ) (raw u τ) := by
  induction n with
  | zero => exact Poly.const _
  | succ n ih =>
    rw [degree_cons]
    have h : Poly 1 (fun x : Coord (n+2) => ∑ j, rest x j) :=
      Poly.sum _ (fun j _ => Poly.coord j.succ)
    exact (homogeneous_poly (Poly.coord 0) h _ _ _).mul (poly_rest (ih (rest u) (rest τ)))

@[fun_prop] theorem raw_cont (u : Shape (n+1)) (τ : Index n) : Continuous (raw u τ) :=
  (raw_poly u τ).continuous

theorem raw_scale (u : Shape (n+1)) (τ : Index n) (x : Coord (n+1)) (c : ℝ) :
    raw u τ (c • x) = c ^ degree τ * raw u τ x := by
  induction n with
  | zero => simp [degree,raw]
  | succ n ih =>
    have he : rest (c • x) = c • rest x := rfl
    rw [raw,raw,he,ih,degree_cons,pow_add]
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,homogeneous_scale]
    ring

def line (u : Shape (n+2)) (τ : Index (n+1)) (z : ℝ) :=
  (1-z)^degree (rest τ) * jac (first u) (shift u (degree (rest τ))) (τ 0) z

theorem raw_split (u : Shape (n+2)) (τ : Index (n+1)) (z : ℝ)
    {x : Coord (n+1)} (hx : Simplex x) :
    raw u τ (splitPoint (z,x)) = line u τ z * raw (rest u) (rest τ) x := by
  have he : rest (splitPoint (z,x)) = (1-z) • x := by
    funext j
    simp [rest,splitPoint]
  rw [raw,he,raw_scale]
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hx.2,mul_one,
    splitPoint,Fin.cons_zero,line,jac]
  ring

def normalized (u : Shape (n+1)) (τ : Index n) (x : Coord (n+1)) :=
  raw u τ x / Real.sqrt (normSq u τ)

theorem normalized_poly (u : Shape (n+1)) (τ : Index n) :
    Poly (degree τ) (normalized u τ) := by
  unfold normalized
  simpa only [div_eq_inv_mul] using (raw_poly u τ).scale (Real.sqrt (normSq u τ))⁻¹

theorem line_inner (u : Shape (n+2)) (τ σ : Index (n+1)) (he : rest τ = rest σ) :
    pair (first u) (last u) (fun z => line u τ z * line u σ z) =
      if τ = σ then sqNorm (first u) (shift u (degree (rest τ))) (τ 0) else 0 := by
  have H := orthogonal (first_pos u) (shift_pos u (degree (rest τ))) (τ 0) (σ 0)
  simp only [show (τ 0 = σ 0) = (τ = σ) from propext ⟨coord_ext τ σ he,fun h => h ▸ rfl⟩] at H
  rw [← H,test,shift,← shift_pair]
  congr 1
  funext z
  unfold line shift
  rw [he]
  ring

theorem avg_one (u : Shape (n+1)) : avg u (fun _ => 1) = 1 := by simp [avg]

theorem inner (u : Shape (n+1)) (τ σ : Index n) :
    avg u (fun x => raw u τ x * raw u σ x) = if τ = σ then normSq u τ else 0 := by
  induction n with
  | zero =>
    rw [ite_eq_left (Subsingleton.elim τ σ)]
    simp [raw,normSq,avg_one]
  | succ n ih =>
    rw [split_avg u (by fun_prop) (fun z => line u τ z * line u σ z)
      (fun x => raw (rest u) (rest τ) x * raw (rest u) (rest σ) x)
      (by intro z x _ hx;rw [raw_split _ _ _ hx.simplex,raw_split _ _ _ hx.simplex];ring),ih]
    by_cases h : rest τ = rest σ
    · rw [ite_eq_left h,line_inner u τ σ h]
      split
      · rfl
      · rw [zero_div,zero_mul]
    · have h' : τ ≠ σ := fun e => h (e ▸ rfl)
      rw [ite_eq_right h,ite_eq_right h',mul_zero]

theorem orthonormal (u : Shape (n+1)) (τ σ : Index n) :
    avg u (fun x => normalized u τ x * normalized u σ x) = if τ = σ then 1 else 0 := by
  have H := inner u τ σ
  unfold normalized avg
  simp_rw [div_mul_div_comm,integral_div]
  unfold avg at H
  rw [H]
  split
  · subst σ
    rw [Real.mul_self_sqrt (normSq_pos u τ).le,div_self (normSq_pos u τ).ne']
  · rw [zero_div]

def multiplier : {n : ℕ} → Shape (n+1) → Index n → ℝ
  | 0, _, _ => 1
  | _+1, u, τ => scale (first u) (shift u (degree (rest τ))) (τ 0) *
      multiplier (rest u) (rest τ)

def numerator : {n : ℕ} → Shape (n+1) → Index n → ℝ
  | 0, _, _ => 1
  | _+1, u, τ => normFactor (first u) (shift u (degree (rest τ))) (τ 0) *
      numerator (rest u) (rest τ)

def constant (u : Shape (n+1)) (τ : Index n) :=
  numerator u τ / rising (sum u) (2*degree τ)

theorem multiplier_pos (u : Shape (n+1)) (τ : Index n) : 0 < multiplier u τ := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos (scale_pos (first_pos u) (shift_pos u _) _) (ih _ _)

theorem constant_eq (u : Shape (n+1)) (τ : Index n) :
    constant u τ = multiplier u τ ^ 2 * normSq u τ := by
  induction n with
  | zero => simp [constant,numerator,degree,rising,multiplier,normSq]
  | succ n ih =>
    rw [multiplier,normSq,mul_pow,mul_mul_mul_comm,← ih,constant,constant,
      numerator,degree_cons,sum_eq]
    exact (constant_step (first_pos u) (last_pos u) _ _ _).symm

theorem constant_pos (u : Shape (n+1)) (τ : Index n) : 0 < constant u τ := by
  rw [constant_eq]
  exact mul_pos (pow_pos (multiplier_pos u τ) _) (normSq_pos u τ)

def product (u : Shape (n+1)) (τ : Index n) (x : Coord (n+1)) :=
  multiplier u τ * raw u τ x

theorem product_step (u : Shape (n+2)) (τ : Index (n+1)) (z : ℝ)
    {x : Coord (n+1)} (hx : Simplex x) :
    product u τ (splitPoint (z,x)) = shiftedJacobi (first u) (shift u (degree (rest τ)))
      (τ 0) z * (1-z)^degree (rest τ) * product (rest u) (rest τ) x := by
  rw [product,multiplier,raw_split _ _ _ hx,product,line,shiftedJacobi]
  ring

theorem normalized_eq (u : Shape (n+1)) (τ : Index n) (x : Coord (n+1)) :
    normalized u τ x = product u τ x / Real.sqrt (constant u τ) := by
  rw [constant_eq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (multiplier_pos u τ).le,
    product,mul_div_mul_left _ _ (multiplier_pos u τ).ne']
  rfl

end FlagAreas.SimplexJacobi
