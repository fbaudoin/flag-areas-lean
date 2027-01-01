module

public import FlagAreas.Bridge.Levy

/-! The characteristic function of the radial bridge at every interior endpoint. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Bridge

variable {n : ℕ} {u x y : Coord n} {r b t s : ℝ}

open ProbabilityTheory

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Coord n} {Z : Ω → State n} {F : State n → Coord n → ℂ}
    {Q : ℝ → ProbabilityMeasure (Coord n)}

open Geometry Construction
open scoped NNReal Matrix.Norms.Operator

theorem realized (hn : 2 ≤ n) (hx : inside x) (ht : 0 < t) (b : ℝ) :
    ∃ (P : ProbabilityMeasure (Sample n)) (X : Sample n → Coord n) (Z : Sample n → State n)
      (Q : ℝ → ProbabilityMeasure (Coord n)) (F : State n → Coord n → ℂ),
        Winding.Exact b t x Q F ∧ Winding.Estimate P X Z F b t := by
  let z : Row n := fun i => ↑(Real.sqrt (x i))
  have he : masses z = x := by
    funext j
    rw [masses]
    simp only [z,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hx.1 j).le]
  have hz : Berger.OnSphere z := by
    change ∑ j, masses z j = 1
    rw [he,hx.2]
  let r : Fin n := ⟨0,by omega⟩
  obtain ⟨V,hV⟩ := Berger.completion r hz
  have hv : InChart V r := by
    intro j
    rw [hV]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hx.1 j)).ne'
  have : NeZero n := ⟨by omega⟩
  obtain ⟨P,U,p,h₀⟩ := Berger.solution b V
  obtain ⟨F,H,G⟩ := Winding.estimate p hn hv h₀ (T := ⟨t,ht.le⟩) ht
  have hw : weights V r = x := by change masses (V r) = x;rw [hV,he]
  rw [hw] at H
  exact ⟨P,_,_,_,F,H,G⟩

theorem phi_bound (hn : 2 ≤ n) (hx : inside x) (hy : inside y) (ht : 0 < t) (b : ℝ)
    (v : State n) : ‖phi b t x y v‖ ≤ Winding.envelope b t v := by
  obtain ⟨_,_,_,_,_,H,G⟩ := realized hn hx ht b
  rw [← exact_phi H hn hx hy ht]
  exact G.bound _ y hy

theorem bridge_limit (hn : 2 ≤ n) (hx : inside x) (hy : inside y) (ht : 0 < t)
    (H : Winding.Exact b t x Q F) (p : Winding.Transform P X Z F) :
    ∃ μ : ProbabilityMeasure (State n), charFun μ = phi b t x y ∧
      ∀ ε : ℕ → ℝ, ∀ hε : ∀ j, 0 < ε j, Tendsto ε atTop (𝓝 0) →
        Tendsto (fun j => ballLaw p hy (ε j) (hε j)) atTop (𝓝 μ) := by
  have he : (fun v => F v y) = phi b t x y := funext (exact_phi H hn hx hy ht)
  obtain ⟨μ,hμ,g⟩ := endpoint_probability p hy (by rw [he];exact (phi_cont hn hx hy ht b).continuousAt)
  exact ⟨μ,(funext hμ).trans he,g⟩

theorem exists_law (hn : 2 ≤ n) (hx : inside x) (hy : inside y) (ht : 0 < t) (b : ℝ) :
    ∃ μ : ProbabilityMeasure (State n), charFun μ = phi b t x y := by
  obtain ⟨_,_,_,_,_,H,G⟩ := realized hn hx ht b
  obtain ⟨μ,hμ,_⟩ := bridge_limit hn hx hy ht H G.toTransform
  exact ⟨μ,hμ⟩

def pdf (b t : ℝ) (x y : Coord n) := Inversion.inverse (phi b t x y)

def measure (b t : ℝ) (x y : Coord n) :=
  volume.withDensity fun z => ENNReal.ofReal (pdf b t x y z)

theorem integrable (hn : 2 ≤ n) (hx : inside x) (hy : inside y) (ht : 0 < t) (hb : b ≠ 0) :
    Integrable (fun v => phi b t x y (Inversion.scale v)) := by
  refine (Winding.integrable_envelope hb ht).mono' ?_ (.of_forall fun _ => phi_bound hn hx hy ht b _)
  exact ((phi_cont hn hx hy ht b).comp (show Continuous (Inversion.scale (V := State n)) by
    unfold Inversion.scale;fun_prop)).aestronglyMeasurable

theorem density_law (hn : 2 ≤ n) (hx : inside x) (hy : inside y) (ht : 0 < t) (hb : b ≠ 0) :
    IsProbabilityMeasure (measure b t x y) ∧ charFun (measure b t x y) = phi b t x y ∧
      ∀ z, 0 ≤ pdf b t x y z := by
  obtain ⟨μ,he⟩ := exists_law hn hx hy ht b
  have hi := integrable hn hx hy ht hb
  rw [← he] at hi
  have hm : measure b t x y = μ := by
    unfold measure pdf
    rw [← he]
    exact (Inversion.density hi).symm
  rw [hm]
  refine ⟨inferInstance,he,?_⟩
  unfold pdf
  rw [← he]
  exact Inversion.inverse_nonneg hi

end FlagAreas.Bridge
