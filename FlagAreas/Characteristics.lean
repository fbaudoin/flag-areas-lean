module

public import FlagAreas.Edges

/-! Local drift and covariance data for the joint generator. -/

@[expose] public noncomputable section

namespace FlagAreas

variable {n : ℕ}

abbrev Cov (n : ℕ) := Fin n → Fin n → ℝ

/-- Infinitesimal first and second moments in radial and angular coordinates.
The mixed block is indexed with the radial coordinate first. -/
@[ext] structure Characteristics (n : ℕ) where
  radial : Coord n
  angle : Coord n
  rr : Cov n
  aa : Cov n
  ra : Cov n

/-- Ambient Itô operator, with both orders of the mixed partial derivatives. -/
def Characteristics.apply (c : Characteristics n) (f : Coord n → Coord n → ℂ)
    (x a : Coord n) : ℂ :=
  ∑ j, ((c.radial j : ℂ) * D j (fun y => f y a) x + (c.angle j : ℂ) * D j (f x) a +
    ∑ k, ((c.rr j k / 2 : ℝ) * D k (D j (fun y => f y a)) x +
      (c.aa j k / 2 : ℝ) * D k (D j (f x)) a +
      (c.ra j k / 2 : ℝ) * (D k (fun b => D j (fun y => f y b) x) a +
        D j (fun y => D k (f y) a) x)))

def jointData (x : Coord n) : Characteristics n where
  radial j := 2 * (1 - (n : ℝ) * x j)
  angle _ := 0
  rr j k := if j = k then 4 * x j * (1 - x j) else -4 * x j * x k
  aa j k := if j = k then (1 - x j) / x j else 1
  ra _ _ := 0

theorem jointData_apply (f : Coord n → Coord n → ℂ) (x a : Coord n) :
    (jointData x).apply f x a = jointGenerator f x a := by
  unfold Characteristics.apply jointGenerator
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← add_assoc]
  congr 1
  · simp [jointData]
    ring
  · refine Finset.sum_congr rfl fun k hk => ?_
    have h := (Finset.mem_erase.mp hk).1.symm
    simp [jointData, h]
    ring

/-- The two components are the real and imaginary Brownian drivers on a pair. -/
abbrev EdgeField (n : ℕ) := Fin n → Fin n → Fin n → ℝ × ℝ

def brackets (u v : EdgeField n) (j k : Fin n) : ℝ :=
  pairs fun i l => (u i l j).1 * (v i l k).1 + (u i l j).2 * (v i l k).2

def realField (x : Coord n) : EdgeField n := fun i l j => (radialNoise x i l j, 0)
def imagField (x : Coord n) : EdgeField n := fun i l j => (0, angularNoise x i l j)

theorem mixed_covariance (x : Coord n) (j k : Fin n) :
    brackets (realField x) (imagField x) j k = 0 := by
  simp [brackets, realField, imagField, pairs]

def edgeData (x : Coord n) : Characteristics n where
  radial j := 2 * (1 - (n : ℝ) * x j)
  angle _ := 0
  rr := brackets (realField x) (realField x)
  aa := brackets (imagField x) (imagField x)
  ra := brackets (realField x) (imagField x)

theorem edge_rr {x : Coord n} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) :
    (edgeData x).rr = (jointData x).rr := by
  funext j k
  simpa [edgeData, jointData, brackets, realField] using radial_covariance hx hs j k

theorem edgeData_eq {x : Coord n} (hx : ∀ i, 0 < x i) (hs : ∑ i, x i = 1) :
    edgeData x = jointData x := by
  have hr := edge_rr (fun i => (hx i).le) hs
  have ha : (edgeData x).aa = (jointData x).aa := by
    funext j k
    simpa [edgeData, jointData, brackets, imagField] using angular_covariance hx hs j k
  have hm : (edgeData x).ra = (jointData x).ra := funext fun j => funext (mixed_covariance x j)
  exact Characteristics.ext rfl rfl hr ha hm

/-- For radial observations the angular coefficients can be singular.
The identity still holds on the entire closed simplex. -/
theorem edgeData_radial {x : Coord n} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (g : Coord n → ℂ) (a : Coord n) :
    (edgeData x).apply (fun y _ => g y) x a = jointGenerator (fun y _ => g y) x a := by
  rw [← jointData_apply, Characteristics.apply, Characteristics.apply, edge_rr hx hs]
  simp [D, edgeData, jointData, mixed_covariance]

end FlagAreas
