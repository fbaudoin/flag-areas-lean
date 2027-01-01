module

public import FlagAreas.Geometry.Curves
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Second-order chain rule in the ambient radial and angular coordinates. -/

open Filter Topology Function Complex

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {n : ℕ}

abbrev Test (n : ℕ) := Coord n → Coord n → ℂ

def dx (f : Test n) (j : Fin n) : Test n := fun x a => D j (fun y => f y a) x

def da (f : Test n) (j : Fin n) : Test n := fun x a => D j (f x) a

private theorem update_deriv (x : Coord n) (j : Fin n) :
    HasDerivAt (update x j) (Pi.single j 1) (x j) := by
  apply hasDerivAt_pi.mpr
  intro i
  by_cases h : i = j
  · subst i; simpa using hasDerivAt_id' (x j)
  · simpa [h, Pi.single_apply] using hasDerivAt_const (x j) (x i)

variable {f : Test n} {x a : Coord n}

theorem dx_eq (hf : DifferentiableAt ℝ (uncurry f) (x,a)) (j : Fin n) :
    dx f j x a = fderiv ℝ (uncurry f) (x,a) (Pi.single j 1, 0) := by
  have H := (update_deriv x j).prodMk (hasDerivAt_const (x j) a)
  have he : (update x j (x j), a) = (x,a) := by simp
  rw [← he] at hf
  have h := hf.hasFDerivAt.comp_hasDerivAt (x j) (f := fun s => (update x j s, a)) H
  rw [he] at h
  exact h.deriv

theorem da_eq (hf : DifferentiableAt ℝ (uncurry f) (x,a)) (j : Fin n) :
    da f j x a = fderiv ℝ (uncurry f) (x,a) (0, Pi.single j 1) := by
  have H := (hasDerivAt_const (a j) x).prodMk (update_deriv a j)
  have he : (x, update a j (a j)) = (x,a) := by simp
  rw [← he] at hf
  have h := hf.hasFDerivAt.comp_hasDerivAt (a j) (f := fun s => (x, update a j s)) H
  rw [he] at h
  exact h.deriv

theorem partial_diff (hf : ContDiffAt ℝ 2 (uncurry f) (x,a)) (j : Fin n) :
    DifferentiableAt ℝ (uncurry (dx f j)) (x,a) ∧ DifferentiableAt ℝ (uncurry (da f j)) (x,a) := by
  have H := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  constructor
  · refine (H.clm_apply (differentiableAt_const (Pi.single j 1, (0 : Coord n)))).congr_of_eventuallyEq ?_
    filter_upwards [hf.eventually (by norm_num)] with p hp
    exact dx_eq (x := p.1) (a := p.2) (hp.differentiableAt (by norm_num)) j
  · refine (H.clm_apply (differentiableAt_const ((0 : Coord n), Pi.single j 1))).congr_of_eventuallyEq ?_
    filter_upwards [hf.eventually (by norm_num)] with p hp
    exact da_eq (x := p.1) (a := p.2) (hp.differentiableAt (by norm_num)) j

def firstOrder (f : Test n) (x a v b : Coord n) : ℂ :=
  ∑ j, ((v j : ℂ) * dx f j x a + (b j : ℂ) * da f j x a)

theorem firstOrder_eq (hf : DifferentiableAt ℝ (uncurry f) (x,a)) (v b : Coord n) :
    firstOrder f x a v b = fderiv ℝ (uncurry f) (x,a) (v,b) := by
  have hv : (∑ j, (v j • (Pi.single j 1, (0 : Coord n)) +
      b j • ((0 : Coord n), Pi.single j 1))) = (v,b) := by
    ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply, Finset.sum_apply]
  conv_rhs => rw [← hv, map_sum]
  simp only [firstOrder, dx_eq hf, da_eq hf, map_add, map_smul, Complex.real_smul]

theorem chain_first {X A : ℝ → Coord n} {v b : Coord n} {t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry f) (X t,A t))
    (hX : ∀ j, HasDerivAt (fun s => X s j) (v j) t)
    (hA : ∀ j, HasDerivAt (fun s => A s j) (b j) t) :
    HasDerivAt (fun s => f (X s) (A s)) (firstOrder f (X t) (A t) v b) t := by
  rw [firstOrder_eq hf]
  exact hf.hasFDerivAt.comp_hasDerivAt t (f := fun s => (X s, A s))
    (((hasDerivAt_pi (φ := X) (φ' := v)).mpr hX).prodMk ((hasDerivAt_pi (φ := A) (φ' := b)).mpr hA))


def secondOrder (f : Test n) (x a v b w c : Coord n) : ℂ :=
  ∑ j, ((w j : ℂ) * dx f j x a + (v j : ℂ) * firstOrder (dx f j) x a v b +
    ((c j : ℂ) * da f j x a + (b j : ℂ) * firstOrder (da f j) x a v b))

variable {X A : ℝ → Coord n} {v b w c : Coord n}

def speed (X : ℝ → Coord n) (t : ℝ) : Coord n := fun j => deriv (fun s => X s j) t

theorem chain_second (hf : ContDiffAt ℝ 2 (uncurry f) (x,a))
    (hX : ∀ j, Jet (fun s => X s j) (x j) (v j) (w j))
    (hA : ∀ j, Jet (fun s => A s j) (a j) (b j) (c j)) :
    HasDerivAt (deriv (fun s => f (X s) (A s))) (secondOrder f x a v b w c) 0 := by
  have ex : X 0 = x := funext fun j => (hX j).value
  have ea : A 0 = a := funext fun j => (hA j).value
  subst x a
  have vx (j : Fin n) := (hX j).velocity
  have va (j : Fin n) := (hA j).velocity
  have he : deriv (fun s => f (X s) (A s)) =ᶠ[𝓝 0]
      fun t => firstOrder f (X t) (A t) (speed X t) (speed A t) := by
    have H := ((hasDerivAt_pi (φ := X) (φ' := v)).mpr vx).prodMk
      ((hasDerivAt_pi (φ := A) (φ' := b)).mpr va)
    have h1 := H.continuousAt.eventually (hf.eventually (by norm_num))
    filter_upwards [h1, eventually_all.mpr (fun j => (hX j).regular),
      eventually_all.mpr (fun j => (hA j).regular)] with t ht htX htA
    exact (chain_first (f := f) (X := X) (A := A) (v := speed X t) (b := speed A t)
      (ht.differentiableAt (by norm_num)) (fun j => (htX j).hasDerivAt)
      (fun j => (htA j).hasDerivAt)).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  unfold secondOrder
  change HasDerivAt (fun t => ∑ j, ((speed X t j : ℂ) * dx f j (X t) (A t) +
    (speed A t j : ℂ) * da f j (X t) (A t))) _ _
  apply HasDerivAt.fun_sum
  intro j _
  have hx := (hX j).acceleration.ofReal_comp.mul
    (chain_first (X := X) (A := A) (partial_diff hf j).1 vx va)
  have ha := (hA j).acceleration.ofReal_comp.mul
    (chain_first (X := X) (A := A) (partial_diff hf j).2 vx va)
  rw [(hX j).velocity.deriv] at hx
  rw [(hA j).velocity.deriv] at ha
  exact hx.add ha


def curveData (v b w c : Coord n) : Characteristics n where
  radial j := w j / 2
  angle j := c j / 2
  rr j k := v j * v k
  aa j k := b j * b k
  ra j k := v j * b k

theorem curveData_apply (f : Test n) (x a v b w c : Coord n) :
    (curveData v b w c).apply f x a = secondOrder f x a v b w c / 2 := by
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  simp only [Characteristics.apply, curveData, secondOrder, firstOrder, dx, da, ofReal_div,
    ofReal_ofNat, ofReal_mul, Finset.mul_sum, Finset.sum_mul, add_mul, mul_add,
    Finset.sum_add_distrib]
  have H : ∀ F : Fin n → Fin n → ℂ, (∑ j, ∑ k, (v j : ℂ) * b k / 2 * F j k * 2) =
      ∑ k, ∑ j, (b k : ℂ) * (v j * F j k) := by
    intro F
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [H (fun j k => D j (fun y => D k (f y) a) x)]
  simp_rw [show ∀ z y : ℂ, z / 2 * y * 2 = z * y by intros; ring, mul_assoc]
  unfold dx da
  abel

theorem chain_ito (hf : ContDiffAt ℝ 2 (uncurry f) (x,a))
    (hX : ∀ j, Jet (fun s => X s j) (x j) (v j) (w j))
    (hA : ∀ j, Jet (fun s => A s j) (a j) (b j) (c j)) :
    deriv (deriv (fun s => f (X s) (A s))) 0 / 2 = (curveData v b w c).apply f x a := by
  rw [(chain_second hf hX hA).deriv, curveData_apply]

end FlagAreas.Geometry
