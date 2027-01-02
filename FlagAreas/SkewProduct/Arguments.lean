module

public import FlagAreas.SkewProduct.Masses
public import FlagAreas.SkewProduct.WindingLimit

/-! Any continuous choice of arguments in §5 gives the same winding increments. -/

open Filter Topology MeasureTheory Set ProbabilityTheory FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {Z : ℝ → Ω → Row n} {η : ℝ → Ω → State n}
    {b : ℝ} {z : Row n} {a : State n}

def Arguments (P : Measure Ω) (Z : ℝ → Ω → Row n) (η : ℝ → Ω → State n) : Prop :=
  ∀ᵐ ω ∂P, ContinuousOn (fun t => η t ω) (Ici 0) ∧ ∀ t, 0 ≤ t → ∀ j,
    (‖Z t ω j‖ : ℂ) * Complex.exp (↑(η t ω j) * Complex.I) = Z t ω j

theorem argument_increment {u : ℝ → ℂ} {f : ℝ → ℝ}
    (hc : ContinuousOn u (Ici 0)) (hn : ∀ t, 0 ≤ t → u t ≠ 0)
    (hf : ContinuousOn f (Ici 0))
    (he : ∀ t, 0 ≤ t → (‖u t‖ : ℂ) * Complex.exp (↑(f t) * Complex.I) = u t)
    {t : ℝ} (ht : 0 ≤ t) : increment u t = f t - f 0 := by
  let L (s : ℝ) : ℂ := ↑(Real.log ‖u s‖) + ↑(f s) * Complex.I
  have H : ContinuousOn L (Ici 0) :=
    (hc.norm.log (fun s hs => norm_ne_zero_iff.mpr (hn s hs))).ofReal.add
      (hf.ofReal.mul continuousOn_const)
  have E (s : ℝ) (hs : s ∈ Icc 0 t) : Complex.exp (L s) = u s := by
    unfold L
    rw [Complex.exp_add,← Complex.ofReal_exp,Real.exp_log (norm_pos_iff.mpr (hn s hs.1))]
    exact he s hs.1
  rw [increment_eq ht (H.mono Icc_subset_Ici_self) E]
  simp [L]

open SkewProduct

variable [IsProbabilityMeasure P]

theorem Arguments.increments (e : Arguments P Z η) (hn : 2 ≤ n) (p : Diffusion b P ℱ Z)
    (hi : ∀ᵐ ω ∂P, Z 0 ω = z) (hne : ∀ j, z j ≠ 0) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → wind Z t ω = η t ω - η 0 ω := by
  filter_upwards [e,p.paths,sphere_nonexit hn p hi hne] with ω h hp hz t ht
  ext j
  simp only [wind,WithLp.ofLp_toLp,max_eq_left ht,PiLp.sub_apply]
  exact argument_increment ((continuous_apply j).comp_continuousOn hp.1)
    (fun s hs => hz s hs j) ((PiLp.continuous_apply 2 _ j).comp_continuousOn h.1)
    (fun s hs => h.2 s hs j) ht

theorem Diffusion.arguments (hn : 2 ≤ n) (p : Diffusion b P ℱ Z)
    (hi : ∀ᵐ ω ∂P, Z 0 ω = z) (hne : ∀ j, z j ≠ 0)
    (ha : ∀ j, (‖z j‖ : ℂ) * Complex.exp (↑(a j) * Complex.I) = z j) :
    Arguments P Z (fun t ω => a + wind Z t ω) := by
  filter_upwards [p.paths,sphere_nonexit hn p hi hne,hi] with ω hp hz he
  have c (j : Fin n) : ContinuousOn (fun t => Z t ω j) (Ici 0) :=
    (continuous_apply j).comp_continuousOn hp.1
  refine ⟨continuousOn_const.add (wind_continuous ω c hz),?_⟩
  intro t ht j
  have E := increment_phase (c j) (fun s hs => hz s hs j) ht
  have h : Complex.exp (↑(a j) * Complex.I) = Complex.exp (↑(Complex.arg (z j)) * Complex.I) :=
    mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr (hne j) : (‖z j‖ : ℂ) ≠ 0)
      ((ha j).trans (Complex.norm_mul_exp_arg_mul_I _).symm)
  simp only [he,PiLp.add_apply,wind,max_eq_left ht,Complex.ofReal_add,
    add_mul,Complex.exp_add,h] at E ⊢
  exact E

theorem Arguments.cauchy (e : Arguments P Z η) (hn : 2 ≤ n) (p : Diffusion b P ℱ Z)
    (hi : ∀ᵐ ω ∂P, Z 0 ω = z) (hne : ∀ j, z j ≠ 0)
    (ha : ∀ᵐ ω ∂P, η 0 ω = a) :
    Tendsto (fun t : ℝ => P.toProbabilityMeasure.map (fun ω => t⁻¹ • η t ω))
      atTop (𝓝 (limitLaw n)) := by
  apply (Diffusion.winding_limit (P := P.toProbabilityMeasure) hn p hi hne a).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  apply Subtype.ext
  apply Measure.map_congr
  filter_upwards [e.increments hn p hi hne,ha] with ω hw h0
  rw [hw t ht,h0,add_sub_cancel]

end FlagAreas.Berger

namespace FlagAreas.SkewProduct

open Area Berger


variable {n : ℕ} {r : Fin n} {Ω Γ Δ : Type*}
    [m : MeasurableSpace Ω] [k : MeasurableSpace Γ] [l : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Γ} {R : Measure Δ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {ℱ : Filtration ℝ≥0 m} {𝒢 : Filtration ℝ≥0 k} {ℋ : Filtration ℝ≥0 l}
    {X : ℝ → Ω → FullFlag n} {A : ℝ → Ω → State n} {z : Row n}
    {Y : ℝ → Γ → Row n} {V : ℝ → Δ → Row n}

/-- The two equalities in §5 with the actual continuous arguments, the
given independent noises and the prescribed initial masses. -/
theorem argument_laws (hn : 2 ≤ n) (hne : ∀ j, z j ≠ 0)
    (p : Normal.Diffusion P ℱ X) (hx0 : ∀ᵐ x ∂P, (X 0 x).weights r = masses z)
    (hc : ∀ᵐ x ∂P, ContinuousOn (fun s => A s x) (Ici 0))
    (hs : IsArea P r (flagCoordinates X r) A)
    (q : Diffusion (Real.sqrt 2) Q 𝒢 Y) (hj : ∀ᵐ y ∂Q, Y 0 y = z)
    (d : Diffusion 1 R ℋ V) (hk : ∀ᵐ y ∂R, V 0 y = z)
    {η : ℝ → Γ → State n} {ξ : ℝ → Δ → State n}
    (hy : Arguments Q Y η) (hv : Arguments R V ξ)
    {β : Fin n → ℝ≥0 → Ω → ℝ} (hβ : ∀ i, IsBrownianReal (β i) P)
    (hm : ∀ i t, Measurable (β i t)) (hind : iIndepFun (fun i => realPath (β i)) P)
    (hx : IndepFun (Affine.flags X) (inputPaths β) P)
    {D : ℝ≥0 → Δ → ℝ} (hd : IsBrownianReal D R) (hm' : ∀ t, Measurable (D t))
    (hiD : IndepFun (tracePath V) (realPath D) R) :
    let middle := fun y (t : ℝ≥0) => (masses (Y t y),η t y - η 0 y)
    P.map (withColumns r X A β) = Q.map middle ∧
    Q.map middle = R.map (fun v (t : ℝ≥0) => (masses (V t v),
      WithLp.toLp 2 fun j => ξ t v j - ξ 0 v j + D t v)) := by
  obtain ⟨H,K⟩ := mass_process_laws hn hne p hx0 hc hs q hj d hk hβ hm hind hx hd hm' hiD
  have E : Q.map (polarTrace Y) =
      Q.map (fun y (t : ℝ≥0) => (masses (Y t y),η t y - η 0 y)) := by
    apply Measure.map_congr
    filter_upwards [hy.increments hn q hj hne] with y e
    funext t
    exact Prod.ext rfl (e t t.2)
  refine ⟨H.trans E,E.symm.trans (K.trans (Measure.map_congr ?_))⟩
  filter_upwards [hv.increments hn d hk hne] with v e
  funext t
  simp only [withCommon,massPath,e t t.2,PiLp.sub_apply]

end FlagAreas.SkewProduct
