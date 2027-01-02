module

public import FlagAreas.Strong.Smaller
public import FlagAreas.Polar.Angular

/-! The radial stochastic equation expressed entirely in simplex coordinates. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongRadial

open FlagAreas.Strong (Bound)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ 𝒢 : Filtration ℝ≥0 m} {X Y : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t T d R δ : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P] {c : Rates n}


def sigma (k i j : Fin n) (x : Coord n) : ℝ :=
  if i < j then radialNoise x i j k else 0

def drift (k : Fin n) (x : Coord n) : ℝ := 2 * (1 - (n:ℝ) * x k)

def update (X : ℝ → Ω → Coord n) (B : Noise n Ω) (k : Fin n)
    (M : Mesh t) (N : ℕ) (ω : Ω) :=
  (∑ i, ∑ j, Strong.sum (fun s x => sigma k i j (X s x)) (B i j) M N (M.size N) ω) +
    left (fun s => drift k (X s ω)) M N

structure Solution (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (X : ℝ → Ω → Coord n)
    (B : Noise n Ω) (c : Rates n) : Prop where
  brownian : Brownian P ℱ B c
  seen : ∀ t, 0 ≤ t → Measurable[ℱ t.toNNReal] (X t)
  box : ∀ t, 0 ≤ t → ∀ ω i, X t ω i ∈ Icc (0:ℝ) 1
  paths : ∀ᵐ ω ∂P, ContinuousOn (fun s => X s ω) (Ici 0) ∧ ∀ s, 0 ≤ s → ∀ i, 0 < X s ω i
  equation : ∀ k t, 0 ≤ t → ∀ M : Mesh t, TendstoInMeasure P (update X B k M) atTop
    (fun ω => X t ω k - X 0 ω k)

variable {U : ℝ → Ω → Frame n} {r : Fin n}

theorem of_polar (p : ContinuousFrame P ℱ U) (h : Polar.Equations P ℱ r U B c) :
    Solution P ℱ (massPath (rowPath U r)) B c := by
  refine ⟨h.brownian,?_,fun _ _ _ _ => weights_mem _ _ _,?_,?_⟩
  · intro t ht
    have H := p.entry t.toNNReal r
    rw [Real.coe_toNNReal _ ht] at H
    let _ := ℱ t.toNNReal
    exact Measurable.of_eval fun i => (H i).norm.pow_const 2
  · filter_upwards [p.paths,h.inside] with ω hw he
    have hc : Continuous (fun V : Frame n => masses (V r)) :=
      masses_smooth.continuous.comp ((row_smooth r).continuous.comp continuous_subtypeVal)
    exact ⟨hc.comp_continuousOn hw,fun s hs => weight_pos _ _ (he s hs)⟩
  intro k t ht M
  have H := Driver.add (h.radial k t ht M) (drift_limit p (Polar.drift_cont r k) ht M)
  simp only [sub_add_cancel] at H
  refine TendstoInMeasure.congr' ?_ (EventuallyEq.rfl) H
  refine Eventually.of_forall fun N => ae_of_all _ fun ω => ?_
  unfold update
  refine congrArg (fun y => itoSum (Polar.radial r k) U B M N ω + y) ?_
  unfold left
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [shift_eval le_rfl (M.nonneg ht N i),add_zero]
  rfl

end FlagAreas.StrongRadial
