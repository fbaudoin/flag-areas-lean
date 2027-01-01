module

public import FlagAreas.Change.Flow

/-! Evolving a finite initial measure by the shifted transition density. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Gaussian
open FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Patching
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Change

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t T : ℝ} {Y : ℝ → Ω → Coord n}
    {u x : Coord n} {B : Cov n} {E : Set Ω} {k : Index n}

open Dirichlet Spectral
variable {μ : Measure (Coord n)} {X : Ω → Coord n}

def evolve (μ : Measure (Coord n)) (u : Coord n) (P : Measure Ω)
    (X : Ω → Coord n) (s : ℝ) (k : Index n) (t : ℝ) :=
  ∫ ω, flow μ u (X ω) k (t-s) ∂P

variable [IsFiniteMeasure P] (ref : Reference μ) (hn : 2 ≤ n) (hm : Measurable X)
  (hx : ∀ᵐ ω ∂P, inside (X ω))
include ref hn hm hx

theorem evolve_cont (u : Coord n) (s : ℝ) (k : Index n) :
    ContinuousOn (evolve μ u P X s k) (Ici s) := by
  refine continuousOn_of_dominated (μ := P) (bound := fun _ => (1:ℝ))
    (F := fun r ω => flow μ u (X ω) k (r-s))
    (fun r _ => ((flow_meas ref (by omega) u k _).comp hm).aestronglyMeasurable)
    (fun r hr => hx.mono fun _ h => flow_bound ref hn h u k (sub_nonneg.mpr hr))
    (integrable_const _) ?_
  filter_upwards [hx] with ω h
  have hc : ContinuousOn (flow μ u (X ω) k) (Ici 0) :=
    fun r hr => ((flow_jacobi ref hn h u).system k r hr).continuousWithinAt
  exact hc.comp (f := fun r => r-s) (by fun_prop) (fun _ hr => sub_nonneg.mpr hr)

theorem evolve_deriv (u : Coord n) (ht : s < t) (k : Index n) :
    HasDerivAt (evolve μ u P X s k) (rhs u 0 (evolve μ u P X s) k t) t := by
  have hi (l : Index n) : Integrable (fun ω => flow μ u (X ω) l (t-s)) P :=
    (integrable_const (1:ℝ)).mono'
      ((flow_meas ref (by omega) u l _).comp hm).aestronglyMeasurable
      (hx.mono fun _ h => flow_bound ref hn h u l (sub_nonneg.mpr ht.le))
  have hd (ω : Ω) (h : inside (X ω)) (r : ℝ) (hr : s < r) :
      HasDerivAt (fun v => flow μ u (X ω) k (v-s)) (rhs u 0 (flow μ u (X ω)) k (r-s)) r := by
    have H := ((flow_jacobi ref hn h u).system k (r-s)
      (sub_nonneg.mpr hr.le)).hasDerivAt (Ici_mem_nhds (sub_pos.mpr hr))
    simpa [Function.comp_def] using! H.scomp r ((hasDerivAt_id' r).sub_const s)
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r ω => flow μ u (X ω) k (r-s))
    (F' := fun r ω => rhs u 0 (flow μ u (X ω)) k (r-s))
    (bound := fun _ => majorant u k) (Ioi_mem_nhds ht)
    (.of_forall fun r => ((flow_meas ref (by omega) u k _).comp hm).aestronglyMeasurable)
    (hi k) ((flow_rhs_meas ref (by omega) u k _).comp hm).aestronglyMeasurable
    (hx.mono fun _ h r hr => flow_rhs_bound ref hn h u k (sub_nonneg.mpr (le_of_lt hr)))
    (integrable_const _) (hx.mono hd)
  have hl (i : Fin n) (_ : i ∈ Finset.univ) :=
    (hi (lower k i)).mul_const (↑(gain u k i):ℂ)
  have H := he.2
  unfold rhs at H
  rw [integral_sub (integrable_finsetSum _ hl) ((hi k).mul_const _),
    integral_finsetSum _ hl] at H
  simp only [integral_mul_const] at H
  exact H

omit ref hn hm hx in
theorem compare_after {M N : Index n → ℝ → ℂ}
    (mc : ∀ k, ContinuousOn (M k) (Ici s)) (nc : ∀ k, ContinuousOn (N k) (Ici s))
    (md : ∀ r, s < r → ∀ k, HasDerivAt (M k) (rhs u 0 M k r) r)
    (nd : ∀ r, s < r → ∀ k, HasDerivAt (N k) (rhs u 0 N k r) r)
    (init : ∀ k, M k s = N k s) (ht : s ≤ t) (k : Index n) : M k t = N k t := by
  induction k using (measure degree).wf.induction generalizing t with
  | h k ih =>
    let c := (0:ℝ) + loss u (degree k)
    let F (r : ℝ) := (M k r - N k r) * ↑(Real.exp (c*r))
    have hc : ContinuousOn F (Ici s) := ((mc k).sub (nc k)).mul (by fun_prop)
    have hd (r : ℝ) (hr : s < r) : HasDerivAt F 0 r := by
      have ha : (∑ i, M (lower k i) r * ↑(gain u k i)) =
          ∑ i, N (lower k i) r * ↑(gain u k i) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : k i = 0
        · simp [Endpoint.gain,hi]
        · exact congrArg (· * (↑(gain u k i) : ℂ)) (ih _ (lower_degree hi) hr.le)
      convert ((md r hr k).sub (nd r hr k)).mul
        (((hasDerivAt_id' r).const_mul c).exp.ofReal_comp) using 1
      unfold rhs
      rw [ha]
      simp only [c,Pi.sub_apply]
      push_cast
      ring
    have H := Berger.zero_deriv hc hd ht
    simpa [F,init k,Real.exp_ne_zero,sub_eq_zero] using H

end FlagAreas.Change
