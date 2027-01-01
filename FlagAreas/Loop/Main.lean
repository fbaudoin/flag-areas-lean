module

public import FlagAreas.Loop.Polar
public import FlagAreas.Loop.Limit

/-! The winding-class law obtained by conditioning on a return to the start. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Loop

open FlagAreas.Period ProbabilityTheory

variable {n : ℕ} {x y v : Coord n} {b t ε : ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Coord n} {Z : Ω → State n} {F : State n → Coord n → ℂ}
    {Q : ℝ → ProbabilityMeasure (Coord n)} {μ : Measure (Coord n)}

open Geometry Construction
open scoped NNReal Matrix.Norms.Operator

def ReturnLaw (P : Measure Ω) (W : Ω → Row n) (Z : Ω → State n)
    (b t : ℝ) (z : Row n) : Prop :=
  (∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < P.real (W ⁻¹' returns z ε)) ∧
  ∀ k, Tendsto (fun ε =>
    P.real (W ⁻¹' returns z ε ∩ {ω | index (revolutions (Z ω)) = k}) / P.real (W ⁻¹' returns z ε))
    (𝓝[>] 0) (𝓝 (loopWeight b t (masses z) k))

theorem return_limit {z : Row n} {W : Ω → Row n}
    (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hz : Berger.OnSphere z) (hne : ∀ i, z i ≠ 0)
    (H : Winding.Exact b t (masses z) Q F) (p : Winding.Estimate P (masses ∘ W) Z F b t)
    (hQ : (Q t : Measure _) = P.map (masses ∘ W))
    (ha : ∀ᵐ ω ∂P, ∀ i, W ω i ≠ 0 ∧ (‖W ω i‖ : ℂ) *
      Complex.exp (↑(Complex.arg (z i) + Z ω i) * Complex.I) = W ω i) :
    ReturnLaw P W Z b t z := by
  have hx : inside (masses z) := ⟨fun i => pow_pos (norm_pos_iff.mpr (hne i)) _,hz⟩
  obtain ⟨hp,hl⟩ := ratio_limit hn hb ht hx H p hQ
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      W ⁻¹' returns z ε =ᵐ[P] near (masses ∘ W) Z (masses z) ε := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with ε hε
    filter_upwards [ha] with ω hw
    change _ ∧ step z (W ω) ∈ Metric.ball 0 ε ↔ _ ∧ revolutions (Z ω) ∈ allSlabs n ε
    rw [step_eq hne hw,mem_all hε.2.le]
    rfl
  constructor
  · filter_upwards [he,hp] with ε h hp'
    rwa [measureReal_congr h]
  intro k
  refine (hl k).congr' ?_
  filter_upwards [he] with ε h
  rw [measureReal_congr h]
  congr 1
  apply measureReal_congr
  filter_upwards [h] with ω hw
  exact and_congr hw.symm Iff.rfl

/-- At each positive time the winding class, conditioned on a shrinking
neighborhood of the starting sphere point, converges to the loop weights. -/
theorem sphere (hn : 2 ≤ n) (hb : b ≠ 0) (z : Row n)
    (hz : Berger.OnSphere z) (hne : ∀ j, z j ≠ 0) :
    ∃ (P : ProbabilityMeasure (Sample n))
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Sample n)))
      (Z : ℝ → Sample n → Row n),
      Berger.Diffusion b P ℱ Z ∧
      (∀ᵐ ω ∂(P : Measure _), Z 0 ω = z ∧
        ContinuousOn (fun s => wind Z s ω) (Ici 0) ∧
        ∀ s, 0 ≤ s → ∀ j, Z s ω j ≠ 0 ∧
          (‖Z s ω j‖ : ℂ) * Complex.exp (↑(Complex.arg (z j) + wind Z s ω j) * Complex.I) = Z s ω j) ∧
      ∀ t : ℝ, 0 < t → ReturnLaw P (Z t) (wind Z t) b t z ∧
        HasSum (loopWeight b t (masses z)) 1 := by
  obtain ⟨P,ℱ,Z,p,ha,_,H,_⟩ := Winding.sphere_density hn hb z hz hne
  refine ⟨P,ℱ,Z,p,ha,fun t ht => ?_⟩
  obtain ⟨F,hF,g,_⟩ := H ⟨t,ht.le⟩ ht
  exact ⟨return_limit hn hb ht hz hne hF g rfl (ha.mono fun _ h => h.2.2 t ht.le),
    (loop_probability hn hb ht (show inside (masses z) from
      ⟨fun i => pow_pos (norm_pos_iff.mpr (hne i)) _,hz⟩)).2⟩

end FlagAreas.Loop
