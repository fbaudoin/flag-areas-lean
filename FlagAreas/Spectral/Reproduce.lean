module

public import FlagAreas.Spectral.Energy

/-! Degree blocks annihilate lower degrees and recover all polynomial tests. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet

@[expose] public noncomputable section

namespace FlagAreas.Spectral

variable {n : ℕ} {u x y : Coord n} {a t : ℝ} {d i : ℕ}
variable {Q : ℝ → ProbabilityMeasure (Coord n)} {μ : Measure (Coord n)} {s : ℝ}

def project (μ : Measure (Coord n)) (u : Coord n) (i : ℕ) (f : Coord n → ℝ) (x : Coord n) :=
  ∫ z, block u x z i * f z ∂law u μ

theorem decompose (ref : Reference μ) (hn : 0 < n) (u x : Coord n) (d : ℕ)
    {f : Coord n → ℝ} (hf : Continuous f) :
    ∫ z, kernel u d x z * f z ∂law u μ =
      ∑ i ∈ Finset.range (d+1), factor (total (params u)) d i * project μ u i f x := by
  have := ref.probability u hn
  have hi (i : ℕ) : Integrable (fun z => block u x z i * f z) (law u μ) := compact_int ((block_right u x hn i).mul hf)
    ((ref.law_inside u).mono fun _ hz => hz.simplex)
  simp_rw [← recover u x _ hn d,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem low_zero (ref : Reference μ) (hn : 2 ≤ n) (u : Coord n) (hx : Simplex x)
    (k : Index n) (hi : degree k < i) : project μ u i (power k) x = 0 := by
  have hn' : 0 < n := by omega
  have := ref.probability u hn'
  have he (z : Coord n) : block u x z i * power k z = power k z * block u z x i := by
    rw [block_symm,mul_comm]
  unfold project
  simp_rw [he]
  apply annihilate ((ref.law_inside u).mono fun _ hz => hz.simplex) hn'
    (block_left u x hn' i) u k
  intro w hw
  rw [decompose ref hn' u w _ (block_left u x hn' i)]
  apply Finset.sum_eq_zero
  intro j hj
  have hji : j ≠ i := by simp only [Finset.mem_range] at hj;omega
  rw [project,closed_projection ref hn u hw hx,ite_eq_right hji,mul_zero]

theorem reproduce (ref : Reference μ) (hn : 2 ≤ n) (u : Coord n) (hx : Simplex x)
    (k : Index n) (hd : degree k ≤ d) :
    ∑ i ∈ Finset.range (d+1), project μ u i (power k) x = power k x := by
  have hn' : 0 < n := by omega
  let a := total (params u)
  let F (i j : ℕ) := factor a j i * project μ u i (power k) x
  have H := tendsto_finsetSum (f := F) (Finset.range (d+1))
    (fun i _ => (factor_limit a i).mul_const (project μ u i (power k) x))
  simp only [one_mul] at H
  refine tendsto_nhds_unique_of_eventuallyEq H (average_limit u x k 0 hn' hx) ?_
  filter_upwards [eventually_ge_atTop d] with j hj
  rw [← ref.kernel_test u x j k hn',decompose ref hn' u x j (by unfold power;fun_prop)]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj)) ?_
  intro i _ hi
  simp only [Finset.mem_range] at hi
  unfold F
  rw [low_zero ref hn u hx k (by omega : degree k < i),mul_zero]

end FlagAreas.Spectral
