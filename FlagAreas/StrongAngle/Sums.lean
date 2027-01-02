module

public import FlagAreas.StrongAngle.Data

/-! Angular Itô sums as functions of the observed masses and lower triangular drivers. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongAngle

open ProbabilityTheory
open SkewProduct (together)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t : ℝ} [IsProbabilityMeasure P] {c : Rates n}

open StrongRadial (History lower)
variable {Γ : Type*} [m' : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 m'} {Y : Noise n Γ} {Z : ℝ → Γ → Coord n}
    {A : ℝ → Ω → State n} {D : ℝ → Γ → State n}


def coefficient (k i j : Fin n) (x : Coord n) :=
  if j < i then angularNoise x j i k else if i = j ∧ j = k then Real.sqrt 2 else 0

def sums (k : Fin n) (M : Mesh t) (N : ℕ) (z : Data n) :=
  ∑ i, ∑ j, ∑ l ∈ Finset.range (M.size N),
    coefficient k i j (z.1 (M.time N l).toNNReal) *
      (z.2 (M.time N (l+1)).toNNReal (i,j) - z.2 (M.time N l).toNNReal (i,j))

theorem sums_meas (k : Fin n) (M : Mesh t) (N : ℕ) : Measurable (sums k M N) := by
  unfold sums
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    Finset.measurable_fun_sum _ fun l _ => ?_
  have hc : Measurable (coefficient k i j) := by
    unfold coefficient angularNoise edge
    split_ifs <;> fun_prop
  have ma (u : ℝ≥0) : Measurable (fun z : Data n => z.1 u) := (measurable_pi_apply u).comp measurable_fst
  have mb (u : ℝ≥0) : Measurable (fun z : Data n => z.2 u (i,j)) :=
    (measurable_pi_apply (i,j)).comp ((measurable_pi_apply u).comp measurable_snd)
  exact (hc.comp (ma _)).mul ((mb _).sub (mb _))

omit m in
theorem eval_sums (k r : Fin n) (U : ℝ → Ω → Frame n) (B : Noise n Ω)
    (ht : 0 ≤ t) (M : Mesh t) (N : ℕ) (x : Ω) :
    sums k M N (pack (massPath (rowPath U r)) B x) =
      itoSum (Polar.angular r k) U B M N x := by
  unfold sums itoSum ito
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  simp only [pack,lower,Real.coe_toNNReal _ (M.nonneg ht N _)]
  by_cases h : i < j
  · simp [coefficient,Polar.angular,h,h.ne,not_lt_of_ge h.le]
  simp only [h,↓reduceIte]
  rfl

structure Equation (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (X : ℝ → Ω → Coord n)
    (B : Noise n Ω) (A : ℝ → Ω → State n) : Prop where
  seen : ∀ s : ℝ≥0, Measurable[ℱ s] (A s)
  paths : ∀ᵐ x ∂P, ContinuousOn (fun s => A s x) (Ici 0)
  angular : ∀ k t, 0 ≤ t → ∀ M : Mesh t,
    TendstoInMeasure P (fun N => sums k M N ∘ pack X B) atTop (fun x => A t x k)

omit [IsProbabilityMeasure P] in
theorem of_polar {U : ℝ → Ω → Frame n} {r : Fin n}
    (p : ContinuousFrame P ℱ U) (h : Polar.Equations P ℱ r U B c) :
    Equation P ℱ (massPath (rowPath U r)) B (wind (rowPath U r)) := by
  refine ⟨wind_adapted (fun t j => p.entry t r j),?_,?_⟩
  · filter_upwards [p.paths,h.inside] with x hx hi
    exact wind_continuous x (fun j =>
      (continuous_subtypeVal.matrix_elem r j).comp_continuousOn hx) hi
  intro k t ht M
  refine TendstoInMeasure.congr_left (fun N => ?_) (h.angular k t ht M)
  exact ae_of_all _ fun x => (eval_sums k r U B ht M N x).symm

end FlagAreas.StrongAngle
