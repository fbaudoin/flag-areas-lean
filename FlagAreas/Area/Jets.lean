module

public import FlagAreas.Area.Matrix

/-! Second-order calculus for the local area error. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {x v w y b c : E}

theorem Jet.congr (h : Jet f x v w) (he : g =ᶠ[𝓝 0] f) : Jet g x v w := by
  refine ⟨he.self_of_nhds.trans h.value, ?_, h.velocity.congr_of_eventuallyEq he,
    h.acceleration.congr_of_eventuallyEq he.deriv⟩
  filter_upwards [h.regular, he.eventually_nhds] with t ht he'
  exact ht.congr_of_eventuallyEq he'

theorem Jet.add (h : Jet f x v w) (k : Jet g y b c) :
    Jet (fun s => f s + g s) (x+y) (v+b) (w+c) := by
  refine ⟨by rw [h.value, k.value], ?_, h.velocity.add k.velocity, ?_⟩
  · exact (h.regular.and k.regular).mono fun t ht => ht.1.add ht.2
  · exact (h.acceleration.add k.acceleration).congr_of_eventuallyEq
      ((h.regular.and k.regular).mono fun t ht => (ht.1.hasDerivAt.add ht.2.hasDerivAt).deriv)

theorem Jet.scale {f : ℝ → ℝ} {x v w : ℝ} (h : Jet f x v w) (a : ℝ) :
    Jet (fun s => a * f s) (a*x) (a*v) (a*w) := by
  refine ⟨by rw [h.value], h.regular.mono fun t ht => (ht.hasDerivAt.const_mul a).differentiableAt,
    h.velocity.const_mul a, ?_⟩
  exact (h.acceleration.const_mul a).congr_of_eventuallyEq
    (h.regular.mono fun t ht => (ht.hasDerivAt.const_mul a).deriv)

theorem Jet.sq_zero {f : ℝ → ℝ} {w : ℝ} (h : Jet f 0 0 w) :
    Jet (fun s => f s ^ 2) 0 0 0 := by
  refine ⟨by simp [h.value], h.regular.mono fun t ht => ht.pow 2, ?_, ?_⟩
  · simpa [h.value] using! h.velocity.pow 2
  · have H := (h.velocity.const_mul 2).mul h.acceleration
    simp only [h.value, h.velocity.deriv, mul_zero, zero_mul, add_zero] at H
    exact H.congr_of_eventuallyEq (h.regular.mono fun t ht => by
      simpa using! (ht.hasDerivAt.pow 2).deriv)

theorem Jet.toComplex {f : ℝ → ℝ} {x v w : ℝ} (h : Jet f x v w) :
    Jet (fun s => (f s : ℂ)) ↑x ↑v ↑w := by
  refine ⟨by rw [h.value], h.regular.mono fun t ht => ht.hasDerivAt.ofReal_comp.differentiableAt,
    h.velocity.ofReal_comp, ?_⟩
  exact h.acceleration.ofReal_comp.congr_of_eventuallyEq
    (h.regular.mono fun t ht => ht.hasDerivAt.ofReal_comp.deriv)

theorem Jet.imag {f : ℝ → ℂ} {x v w : ℂ} (h : Jet f x v w) :
    Jet (fun s => (f s).im) x.im v.im w.im := by
  refine ⟨by rw [h.value], h.regular.mono fun t ht => (deriv_im ht.hasDerivAt).differentiableAt,
    deriv_im h.velocity, ?_⟩
  exact (deriv_im h.acceleration).congr_of_eventuallyEq
    (h.regular.mono fun t ht => (deriv_im ht.hasDerivAt).deriv)

theorem Jet.normalize {f : ℝ → ℂ} {z v w : ℂ} (h : Jet f z v w) (hz : z ≠ 0) :
    Jet (fun s => f s / z) 1 (v / z) (w / z) := by
  refine ⟨by rw [h.value, div_self hz], h.regular.mono fun t ht => ht.div_const z,
    h.velocity.div_const z, ?_⟩
  exact (h.acceleration.div_const z).congr_of_eventuallyEq
    (h.regular.mono fun t ht => (ht.hasDerivAt.div_const z).deriv)

theorem Jet.quotient {f g : ℝ → ℂ} {w b c : ℂ} (h : Jet f 1 0 w) (k : Jet g 1 b c) :
    Jet (fun s => f s / g s) 1 (-b) (w - c + 2 * b^2) := by
  have hn : g 0 ≠ 0 := by simp [k.value]
  have H := (h.regular.and k.regular).and (k.velocity.continuousAt.eventually_ne hn)
  refine ⟨by simp [h.value, k.value], H.mono fun t ht => ht.1.1.div ht.1.2 ht.2, ?_, ?_⟩
  · simpa [h.value, k.value] using! h.velocity.div k.velocity hn
  · have hd := ((h.acceleration.mul k.velocity).sub (h.velocity.mul k.acceleration)).div
      (k.velocity.pow 2) (pow_ne_zero _ hn)
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, h.value, k.value, h.velocity.deriv, k.velocity.deriv] at hd
    convert hd.congr_of_eventuallyEq (f₁ := deriv (fun s => f s / g s))
      (H.mono fun t ht => (ht.1.1.hasDerivAt.div ht.1.2.hasDerivAt ht.2).deriv) using 1
    ring

theorem Jet.conjugate {f : ℝ → ℂ} {x v w : ℂ} (h : Jet f x v w) :
    Jet (fun s => conj (f s)) (conj x) (conj v) (conj w) := by
  have H {g : ℝ → ℂ} {a : ℂ} {t : ℝ} (hg : HasDerivAt g a t) :
      HasDerivAt (fun s => conj (g s)) (conj a) t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hg
  refine ⟨by rw [h.value], h.regular.mono fun t ht => (H ht.hasDerivAt).differentiableAt,
    H h.velocity, ?_⟩
  exact (H h.acceleration).congr_of_eventuallyEq
    (h.regular.mono fun t ht => (H ht.hasDerivAt).deriv)

theorem Jet.product {f g : ℝ → ℂ} {w b c : ℂ} (h : Jet f 1 0 w) (k : Jet g 1 b c) :
    Jet (fun s => f s * g s) 1 b (w + c) := by
  refine ⟨by simp [h.value, k.value], (h.regular.and k.regular).mono fun t ht =>
    ht.1.mul ht.2, ?_, ?_⟩
  · simpa [h.value, k.value] using! h.velocity.mul k.velocity
  · have H := (h.acceleration.mul k.velocity).add (h.velocity.mul k.acceleration)
    simp only [h.value, k.value, h.velocity.deriv, k.velocity.deriv, zero_mul,
      mul_one, one_mul, add_zero, zero_add] at H
    exact H.congr_of_eventuallyEq ((h.regular.and k.regular).mono fun t ht =>
      (ht.1.hasDerivAt.mul ht.2.hasDerivAt).deriv)

end FlagAreas.Geometry
