module

public import FlagAreas.Bundle.Residual

public import FlagAreas.Immersion.Identify
/-! Exact decomposition of a unitary pivot winding into area and vertical noise. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Bundle

variable {n : ℕ} {r : Fin n}
variable {A B D : Mat n} {U : Frame n}

open Complex
open MeasureTheory Driver Area
open scoped NNReal Matrix.Norms.Operator

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Frame n} {Y : Noise n Ω}
    {t : ℝ} {M : Mesh t}
open FlagAreas.Patching
variable {δ : ℝ} (a : ℝ) (r j : Fin n) (hd : 0 < δ)

omit m in
theorem agree (ht : 0 ≤ t) (M : Mesh t) (ω : Ω)
    (hp : ContinuousOn (fun s => X s ω) (Ici 0))
    (hn : ∀ s, 0 ≤ s → InChart (X s ω) r) :
    ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      meshSum (view (residual a r j (scale_pos k))) X M N ω =
        wind (rowPath X r) t ω j - (partitionSum a r j (affine X r) M N ω +
          Real.sqrt 2 * meshSum (view (Driver.increment (direction j j))) X M N ω) := by
  let z (s : ℝ) := X s ω r j
  have hc : ContinuousOn z (Ici 0) := (continuous_subtypeVal.matrix_elem r j).comp_continuousOn hp
  obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht)
    (hc.norm.mono Icc_subset_Ici_self)
  have hs : Tendsto scale atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  filter_upwards [hs.eventually (gt_mem_nhds (norm_pos_iff.mpr (hn v hv.1 j))),
    mesh_agree a r j ω M ht hp hn] with k hk he
  filter_upwards [he] with N hN
  rw [← sub_sub,← hN,meshSum,meshSum,meshSum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have h₀ := M.mem ht (Finset.mem_range.mp hi).le
  have hz : cutoff (scale k) (scale_pos k) (X (M.time N i) ω r j) = 0 := by
    by_contra h
    change z (M.time N i) ∈ Function.support (cutoff (scale k) (scale_pos k)) at h
    rw [ContDiffBump.support_eq,Metric.mem_ball,dist_zero_right] at h
    exact (not_lt.mpr (hk.le.trans (hmin h₀))) h
  simp only [increments,view,residual,hz,← step_eq 0,step,map_sub,Pi.sub_apply,self,
    sub_zero,zero_mul,add_zero,one_mul,neg_mul]
  rw [sub_eq_add_neg]
  rfl

variable [IsProbabilityMeasure P]

theorem sum_limit (p : ContinuousFrame P ℱ X) (hp : MatrixProblem direction P ℱ X)
    (hn : ∀ᵐ ω ∂P, ∀ s, 0 ≤ s → InChart (X s ω) r) (ht : 0 ≤ t) (M : Mesh t) :
    TendstoInMeasure P (fun N ω => partitionSum a r j (affine X r) M N ω +
      Real.sqrt 2 * meshSum (view (Driver.increment (direction j j))) X M N ω) atTop
      (fun ω => wind (rowPath X r) t ω j) := by
  refine tendsto_of_agree ?_ (fun k => vanish a r j (scale_pos k) p hp ht M) ?_
  · intro k N
    have hw := wind_measurable (Z := rowPath X r) t (fun s _ i => entries p s r i)
    have hw' := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable.comp hw
    exact measurableSet_eq_fun
      (meshSum_measurable p M ht (smooth a r j (scale_pos k)).continuous N)
      (hw'.sub ((partitionSum_measurable a r j (affine_entries p r) M N).add
        (measurable_const.mul (meshSum_measurable p M ht
          (increment_smooth (direction j j)).continuous N))))
  filter_upwards [p.paths,hn] with ω hω h
  exact agree a r j ht M ω hω h

def corrected (X : ℝ → Ω → Frame n) (r : Fin n) (Y : Noise n Ω)
    (t : ℝ) (ω : Ω) : State n :=
  WithLp.toLp 2 fun j => wind (rowPath X r) t ω j - Real.sqrt 2 * Y j j t ω

theorem corrected_sums (p : ContinuousFrame P ℱ X) (hp : MatrixProblem direction P ℱ X)
    (hn : ∀ᵐ ω ∂P, ∀ s, 0 ≤ s → InChart (X s ω) r)
    (h : Developed P ℱ X Y) : AllSums P r (affine X r) (corrected X r Y) := by
  intro T ht M a j
  have H := Driver.sub (sum_limit a r j p hp hn ht M)
    (scalar ((h j j).2 T ht M) (Real.sqrt 2))
  simp only [add_sub_cancel_right] at H
  exact H

theorem winding_split {A : ℝ → Ω → State n} (hp : MatrixProblem direction P ℱ X)
    (hn : ∀ᵐ ω ∂P, ∀ s, 0 ≤ s → InChart (X s ω) r)
    (b : Solution P ℱ X Y 1 n) (h : IsArea P r (affine X r) A)
    (c : ∀ᵐ ω ∂P, ContinuousOn (fun s => A s ω) (Ici 0)) :
    ∀ᵐ ω ∂P, ∀ s, 0 ≤ s → ∀ j, wind (rowPath X r) s ω j =
      A s ω j + Real.sqrt 2 * Y j j s ω := by
  have H := corrected_sums r b.continuous hp hn b.recover
  have hc : ∀ᵐ ω ∂P, ContinuousOn (fun s => corrected X r Y s ω) (Ici 0) := by
    filter_upwards [(b.continuous.lift hn).paths,b.drivers.paths] with ω hx hy
    apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    exact ((PiLp.continuous_apply 2 _ i).comp_continuousOn hx.2).sub
      (continuousOn_const.mul (hy i i).2)
  filter_upwards [Immersion.indistinguishable h H.left c hc] with ω he s hs i
  rw [he s hs]
  simp [corrected]

end FlagAreas.Bundle
