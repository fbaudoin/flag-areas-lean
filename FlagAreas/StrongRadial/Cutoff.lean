module

public import FlagAreas.StrongRadial.Guard

/-! Global Lipschitz bounds for the radial coefficients with a lower cutoff. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongRadial

open FlagAreas.Strong (Bound)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ 𝒢 : Filtration ℝ≥0 m} {X Y : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t T d R δ : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P] {c : Rates n}


open Real
def cut (δ : ℝ) (x : Coord n) : Coord n := fun i => max δ (min 1 (x i))

def coeff (δ : ℝ) (k i j : Fin n) (x : Coord n) := sigma k i j (cut δ x)

theorem cut_eq {x : Coord n} (hu : ∀ i, x i ≤ 1) (hl : ∀ i, δ ≤ x i) : cut δ x = x :=
  funext fun i => by rw [cut,min_eq_right (hu i),max_eq_right (hl i)]

@[fun_prop] theorem coeff_cont (δ : ℝ) (k i j : Fin n) : Continuous (coeff δ k i j) := by
  unfold coeff sigma cut radialNoise edge
  split_ifs <;> fun_prop

theorem sqrt_bound (hδ : δ ∈ Ioc (0:ℝ) 1) (x : Coord n) (i : Fin n) :
    √(cut δ x i) ∈ Icc (√δ) 1 :=
  ⟨sqrt_le_sqrt (le_max_left _ _),sqrt_le_one.mpr (max_le hδ.2 (min_le_left _ _))⟩

theorem sqrt_lip (hδ : δ ∈ Ioc (0:ℝ) 1) (x y : Coord n) (i : Fin n) :
    |√(cut δ x i) - √(cut δ y i)| ≤ (√δ)⁻¹ * |x i - y i| := by
  have H (z : Coord n) : 0 ≤ cut δ z i := hδ.1.le.trans (le_max_left _ _)
  rw [← div_eq_inv_mul,le_div_iff₀ (sqrt_pos.mpr hδ.1)]
  refine (mul_le_mul_of_nonneg_left ((sqrt_bound hδ x i).1.trans
    (le_add_of_nonneg_right (sqrt_nonneg (cut δ y i)))) (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg (cut δ x i)) (sqrt_nonneg (cut δ y i))),
    ← abs_mul,show ∀ a b : ℝ, (a-b)*(a+b) = a^2-b^2 by intros;ring,sq_sqrt (H x),sq_sqrt (H y)]
  unfold cut
  simp only [abs_eq_max_neg]
  grind

def lip (δ : ℝ) := 2 * (√δ)⁻¹

theorem product_lip (hδ : δ ∈ Ioc (0:ℝ) 1) (x y : Coord n) (i j : Fin n) :
    |2*√(cut δ x i)*√(cut δ x j) - 2*√(cut δ y i)*√(cut δ y j)| ≤
      lip δ * (|x i-y i| + |x j-y j|) := by
  have H (w z : ℝ) (hw : 0 ≤ w) (hu : z ≤ 1) : w*z ≤ w :=
    mul_le_of_le_one_right hw hu
  rw [show 2*√(cut δ x i)*√(cut δ x j) - 2*√(cut δ y i)*√(cut δ y j) =
    2*((√(cut δ x i)-√(cut δ y i))*√(cut δ x j) +
      (√(cut δ x j)-√(cut δ y j))*√(cut δ y i)) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold lip
  rw [mul_assoc,mul_add (√δ)⁻¹]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (sqrt_nonneg _)]
  exact add_le_add ((H _ _ (abs_nonneg _) (sqrt_bound hδ x j).2).trans
    (sqrt_lip hδ x y i)) ((H _ _ (abs_nonneg _) (sqrt_bound hδ y i).2).trans
      (sqrt_lip hδ x y j))

theorem coeff_lip (hδ : δ ∈ Ioc (0:ℝ) 1) (x y : Coord n) (k i j : Fin n) :
    |coeff δ k i j x - coeff δ k i j y| ≤ lip δ * (|x i-y i| + |x j-y j|) := by
  have hp : 0 ≤ lip δ * (|x i-y i| + |x j-y j|) := by unfold lip;positivity
  by_cases hij : i < j
  · by_cases hj : j = k
    · simpa [coeff,sigma,show i < k by omega,radialNoise,edge,hj,show i ≠ k by omega] using product_lip hδ x y i j
    by_cases hi : i = k
    · simp only [coeff,sigma,show k < j by omega,ite_true,radialNoise,edge,hj,ite_false,hi,neg_one_mul,zero_add]
      rw [sub_neg_eq_add,neg_add_eq_sub,abs_sub_comm,add_comm]
      exact product_lip hδ x y j k
    simpa [coeff,sigma,hij,radialNoise,edge,hj,hi] using hp
  simpa [coeff,sigma,hij] using hp

end FlagAreas.StrongRadial
