module

import FlagAreas

open FlagAreas MeasureTheory
open scoped NNReal

-- The zero-frequency value is one in every dimension.
example (n : ℕ) (hn : 2 ≤ n) : charFun (limitLaw n) (0 : State n) = 1 := by
  rw [charFun_limitLaw hn]
  simp [limitValue]

-- In dimension two the transform on a coordinate axis has unit scale.
example (s : ℝ) :
    charFun (limitLaw 2) (WithLp.toLp 2 ![s, (0 : ℝ)]) = (Real.exp (-|s|) : ℂ) := by
  rw [charFun_limitLaw (by decide)]
  norm_num [limitValue, Fin.sum_univ_two]

-- The ordered sum includes both (0,1) and (1,0).
example : crossTerm ![(1 : ℝ), 1] = 4 := by
  norm_num [crossTerm, Fin.sum_univ_two, Finset.univ_fin2]

example : crossTerm ![(1 : ℝ), -1] = 0 := by
  norm_num [crossTerm, Fin.sum_univ_two, Finset.univ_fin2]

-- Equal signs add two units of decay in dimension two. Opposite signs cancel.
example : rate ![(1 : ℝ), 1] = 4 := by
  norm_num [rate, crossTerm, Fin.sum_univ_two, Finset.univ_fin2]

example : rate ![(1 : ℝ), -1] = 2 := by
  norm_num [rate, crossTerm, Fin.sum_univ_two, Finset.univ_fin2]

-- In the round case a common frequency cancels the angular correction.
example : quadratic (berger 1) ![(1 : ℝ), 1] = 0 := by
  rw [quadratic_berger]
  norm_num [Fin.sum_univ_two]

example : quadratic (berger 1) ![(1 : ℝ), -1] = 2 := by
  rw [quadratic_berger]
  norm_num [Fin.sum_univ_two]

-- The pivot need not be the last row. Even a one-dimensional flag
-- gives the correct simplex mass and the empty affine column.
open FlagAreas.Geometry
example : weights (1 : Frame 1) 0 0 = 1 := by
  simpa using weights_sum (1 : Frame 1) 0

example (U : Frame 1) : radiusSq U 0 0 = 0 := by
  simp [radiusSq]

-- The lower triangle is the imaginary direction, orthogonal to the real one.
example : metric (direction (0 : Fin 2) 1) (direction 1 0) = 0 := by
  simp [metric_direction]

example (i : Fin 2) : metric (vertical i) (vertical i) = 1 := by
  simpa [direction] using metric_direction i i i i

-- One pair at the midpoint. The radial variables move in opposite
-- directions, while the two angles share the same noise.
example : (edgeData ![(1 : ℝ) / 2, 1 / 2]).rr 0 1 = -1 ∧
    (edgeData ![(1 : ℝ) / 2, 1 / 2]).aa 0 1 = 1 := by
  rw [edgeData_eq (by intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp) (by norm_num [Fin.sum_univ_two])]
  norm_num [jointData]

-- The real and imaginary off-diagonal directions cancel in the
-- unconjugated square. Transposing one factor changes the answer.
example : (∑ a, ∑ b, direction a b (0 : Fin 2) 1 * direction a b 0 1) = 0 := by
  rw [basis_cov]
  simp

example : (∑ a, ∑ b, direction a b (0 : Fin 2) 1 * direction a b 1 0) = -2 := by
  rw [basis_cov]
  simp

-- In the non-pivot slot the move 1 → i contributes -1/2.
example : Area.leftStep (0 : Fin 2) 0 (fun _ _ => 1) (fun _ _ => Complex.I) = -1 / 2 := by
  norm_num [Area.leftStep, show Finset.univ.erase (0 : Fin 2) = {1} by decide]

example (r j : Fin n) (U V : Frame n) (h : flag U = flag V) (W : Mat n) :
    Area.leftStep r j (chart U r) W = Area.leftStep r j (chart V r) W := by
  rw [← flag_chart, h, flag_chart]

-- Both endpoints have modulus one, so their average has the same sign.
example : Area.endpointStep (1/2) (0 : Fin 2) 0 (fun _ _ => 1) (fun _ _ => Complex.I) =
    -1 / 2 := by
  norm_num [Area.endpointStep, Area.leftStep, show Finset.univ.erase (0 : Fin 2) = {1} by decide]

-- At a column's own index the unconjugated quadratic variation is zero.
example (U : Frame n) (r k j : Fin n) (h : InChart U r) :
    ∑ i, ∑ l, affineNoise U r k j i l * affineNoise U r k j i l = 0 := by
  simp [affine_mul U r h]

-- In the same column the diagonal conjugate bracket is positive.
example (U : Frame n) (r k j : Fin n) (h : InChart U r) (hk : k ≠ r) :
    (∑ i, ∑ l, affineNoise U r k j i l * star (affineNoise U r k j i l)).re =
      2 * ((1 + radiusSq U r j) * (1 + ‖chart U r k j‖^2)) := by
  simp only [Complex.star_def]
  rw [affine_mul_conj U r h hk hk]
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  left
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

namespace TwoDimensionalExample

/-! A two-dimensional check of the public interface.
Use the second row as pivot and rotate by a 3-4-5 triangle. -/
open FlagAreas FlagAreas.Area FlagAreas.Geometry Filter Topology MeasureTheory Matrix
open scoped NNReal Matrix.Norms.Operator

noncomputable section

def rotation : Mat 2 := !![(3:ℂ)/5, -(4:ℂ)/5; (4:ℂ)/5, (3:ℂ)/5]

def start : Frame 2 := by
  refine ⟨rotation, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotation, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.star_def, map_ofNat]

theorem rotation_in_chart : InChart start 1 := by
  intro j
  fin_cases j <;> norm_num [start, rotation]

theorem initial_weights : weights start 1 0 = 16/25 ∧ weights start 1 1 = 9/25 := by
  norm_num [weights, start, rotation, norm_div, Complex.norm_ofNat]

theorem check_projection {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 m}
    {U : ℝ → Ω → Frame 2} (P : ProbabilityMeasure Ω) (p : ContinuousFrame P ℱ U)
    (h : ∀ᵐ ω ∂(P : Measure Ω), U 0 ω = start) (q : MatrixProblem direction P ℱ U) :
    FlagDiffusion P ℱ 1 (projection U) ∧
    ∃ A : ℝ → Ω → State 2, (∀ t, Measurable (A t)) ∧
      AllSums P 1 (flagCoordinates (projection U) 1) A ∧
      Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw 2)) :=
  projected_flag_theorem (by decide) rotation_in_chart P p h (Or.inl q)

-- No input process or law. Check the horizontal construction at this rotation.
theorem check_existence :
    ∃ (P : ProbabilityMeasure (Construction.Sample 2))
      (U : ℝ → Construction.Sample 2 → Frame 2)
      (A : ℝ → Construction.Sample 2 → State 2),
      (∀ᵐ ω ∂(P : Measure _), U 0 ω = start) ∧
      AllSums P 1 (flagCoordinates (projection U) 1) A ∧
      Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw 2)) := by
  obtain ⟨P,_,U,A,_,init,_,_,_,sums,lim⟩ :=
    flag_area_existence (by decide) rotation_in_chart horizontalDir (Or.inr rfl)
  exact ⟨P,U,A,init,sums,lim⟩

-- The flag-only theorem also gives a continuous area on the full unitary model.
theorem check_continuous :
    ∃ (P : ProbabilityMeasure (Construction.Sample 2))
      (A : ℝ → Construction.Sample 2 → State 2),
      (∀ᵐ ω ∂(P : Measure _), Continuous (fun t => A t ω)) ∧
      Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw 2)) := by
  have hw : ∀ j, 0 < (flag start).weights 1 j := by
    rw [flag_weights]
    exact weight_pos _ _ rotation_in_chart
  obtain ⟨P,_,_,A,_,_,_,_,hc,_,hl⟩ :=
    continuous_flag_area (by decide) (flag start) hw
  exact ⟨P,A,hc,hl⟩

end
end TwoDimensionalExample

section
open scoped FlagAreas.Normal FlagAreas.Atlas ContDiff Matrix.Norms.Operator

-- The atlas uses the original topology on nested flags.
example (n : ℕ) :
    IsManifold (modelWithCornersSelf ℝ (Atlas.Space n)) ∞ (Geometry.FullFlag n) :=
  inferInstance

example (n : ℕ) (W : Geometry.FullFlag n) : chartAt (Atlas.Space n) W W = 0 := by
  change Atlas.localChart (Normal.rep W) W = 0
  simpa using Atlas.center_zero (Normal.rep W)
end

section
open scoped FlagAreas.Normal FlagAreas.Atlas FlagAreas.Riemann Matrix.Norms.Operator ContDiff Bundle

example (n : ℕ) :
    IsRiemannianManifold (modelWithCornersSelf ℝ (Atlas.Space n)) (Geometry.FullFlag n) :=
  inferInstance

example (n : ℕ) :
    IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ (Atlas.Space n)) ∞ (Atlas.Space n)
      (fun W : Geometry.FullFlag n => Atlas.Tangent W) := inferInstance
end

section
open Filter Topology ProbabilityTheory Geometry Manuscript
open scoped FlagAreas.Normal Matrix.Norms.Operator

-- §5, lines 1144–1148. Arbitrary coordinate speeds give the same limit.
-- Sublinear growth suffices even without independence from the flag.
example {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} {r : Fin (n+1)}
    {X : ℝ → Ω → FullFlag (n+1)} {A : ℝ → Ω → State (n+1)}
    (h : WithArea P ℱ r X A) (hn : 0 < n) (c : Coord (n+1))
    (B : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hb : ∀ i, IsBrownianReal (B i) P)
    (hm : ∀ i s, Measurable (B i s)) :
    Tendsto (fun t : ℝ => P.toProbabilityMeasure.map (fun ω => t⁻¹ •
      (A t ω + WithLp.toLp 2 (fun i => c i * B i t.toNNReal ω))))
      atTop (𝓝 (limitLaw (n+1))) := by
  let Z (t : ℝ) (ω : Ω) : State (n+1) := t⁻¹ • A t.toNNReal ω
  apply Area.transfer_limit P.toProbabilityMeasure (X := Z)
  · exact fun t => (h.meas t.toNNReal).const_smul t⁻¹
  · intro t ht
    have H : Measurable (A t) := by simpa [Real.coe_toNNReal _ ht] using h.meas t.toNNReal
    have G : Measurable (fun ω => (WithLp.toLp 2 fun i => c i * B i t.toNNReal ω : State (n+1))) :=
      (PiLp.continuous_toLp 2 _).measurable.comp
        (Measurable.of_eval fun i => measurable_const.mul (hm i _))
    exact ((H.add G).const_smul t⁻¹).aemeasurable
  · refine (area_limit hn h.diffusion h.initial h.integral).1.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp only [Z,Real.coe_toNNReal _ ht]
  intro j
  let D (t : ℝ) (ω : Ω) := c j * (B j t.toNNReal ω / t)
  have hd : TendstoInMeasure P D atTop (fun _ => 0) := by
    intro ε hε
    apply tendsto_iff_seq_tendsto.mpr
    intro a ha
    have i : TendstoInMeasure P (D ∘ a) atTop (fun _ => 0) := by
      apply tendstoInMeasure_of_tendsto_ae
      · exact fun _ => (measurable_const.mul ((hm j _).div_const _)).aestronglyMeasurable
      filter_upwards [Clock.strong_law (hb j) (hm j)] with ω hw
      simpa only [D,Function.comp_apply,mul_zero] using! (hw.comp ha).const_mul (c j)
    exact i ε hε
  intro ε hε
  refine (hd ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have E (ω : Ω) : D t ω = (t⁻¹ • (A t ω +
      WithLp.toLp 2 (fun i => c i * B i t.toNNReal ω))) j - Z t ω j := by
    simp only [D,Z,Real.coe_toNNReal _ ht,PiLp.smul_apply,PiLp.add_apply,
      smul_eq_mul]
    ring
  simp only [E]
  rfl
end
