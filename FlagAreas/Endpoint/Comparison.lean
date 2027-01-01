module

public import FlagAreas.Endpoint.Equations
public import FlagAreas.MatrixLimit

/-! Comparison of radial endpoint transforms for constant angular perturbations. -/

open Filter Topology MeasureTheory Set Complex Function
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Endpoint

variable {n : ℕ} {u : Coord n} {b : ℝ} {M N : Index n → ℝ → ℂ}

theorem lower_degree {k : Index n} {i : Fin n} (h : k i ≠ 0) :
    degree (lower k i) < degree k := by
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : j = i
    · subst j
      simp [lower]
    · simp [lower,hj]
  · exact ⟨i, Finset.mem_univ _, by simp [lower]; omega⟩

theorem System.shift (H : System u b M) (d : ℝ) (z : ℂ) :
    System u (b - d) (fun k t => M k t * ↑(Real.exp (d*t)) * z) := by
  intro k t ht
  have hd := (((hasDerivAt_id' t).const_mul d).exp.ofReal_comp)
  convert ((H k t ht).mul hd.hasDerivWithinAt).mul_const z using 1
  unfold rhs
  simp only [sub_mul, Finset.sum_mul]
  have he : (∑ i, M (lower k i) t * ↑(Real.exp (d*t)) * z * ↑(gain u k i)) =
      ∑ i, M (lower k i) t * ↑(gain u k i) * ↑(Real.exp (d*t)) * z :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  simp only [← Finset.sum_mul]
  push_cast
  ring

theorem System.unique (H : System u b M) (K : System u b N) (init : ∀ k, M k 0 = N k 0)
    (k : Index n) (t : ℝ) (ht : 0 ≤ t) : M k t = N k t := by
  induction k using (measure degree).wf.induction generalizing t with
  | h k ih =>
    let c := b + loss u (degree k)
    let F (s : ℝ) := (M k s - N k s) * ↑(Real.exp (c*s))
    have D : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt F ((fun _ => (0 : ℂ)) s) (Ici 0) s := by
      intro s hs
      have he : (∑ i, M (lower k i) s * ↑(gain u k i)) =
          ∑ i, N (lower k i) s * ↑(gain u k i) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : k i = 0
        · simp [gain,hi]
        · rw [ih _ (lower_degree hi) s hs]
      have hd := (((hasDerivAt_id' s).const_mul c).exp.ofReal_comp)
      convert ((H k s hs).sub (K k s hs)).mul hd.hasDerivWithinAt using 1
      unfold rhs
      rw [he]
      unfold c
      simp only [Pi.sub_apply]
      push_cast
      ring
    have E := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le D
      (C := 0) (by simp) (show t ∈ Ici 0 from ht) (mem_Ici.mpr le_rfl)
    have he : F t = F 0 := by symm; simpa [sub_eq_zero] using E
    simpa [F,init,Real.exp_ne_zero,sub_eq_zero] using he

open FlagAreas.Geometry

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n}
    {r : Fin n} {D : Directions n} {B : Cov n}

theorem system_of_matrix (problem : MatrixProblem D P ℱ U)
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r))
    (hn : 2 ≤ n) (hv : InChart V r) (p : ContinuousFrame P ℱ U) (init : ∀ᵐ ω ∂P, U 0 ω = V)
    (u : Coord n) : System u (rate u + quadratic B u)
      (moment P (massPath (rowPath U r)) (wind (rowPath U r)) u) := by
  have hp := problem.interior h hn hv p init
  intro k t ht
  rw [← integral_generator u k hp B t ht]
  exact problem.dynkin h hn hv p init (mixed_smooth u k) (bounded u k hp B) t ht


theorem compare {b' : ℝ} (H : System u b M) (K : System u b' N)
    (init : ∀ k, M k 0 = N k 0) (k : Index n) (t : ℝ) (ht : 0 ≤ t) :
    M k t = N k t * ↑(Real.exp ((b' - b)*t)) := by
  have E := K.shift (b' - b) 1
  rw [sub_sub_cancel] at E
  simpa only [mul_one] using H.unique E (fun l => by simp [init]) k t ht

theorem initial {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n} {x : Coord n} {a : State n}
    (init : ∀ᵐ ω ∂P, Y 0 ω = x ∧ A 0 ω = a) (u : Coord n) (k : Index n) :
    moment P Y A u k 0 = mixed u k x a := by
  unfold moment
  calc
    _ = ∫ _ω, mixed u k x a ∂P := integral_congr_ae (init.mono fun ω h => by rw [h.1,h.2])
    _ = _ := by simp

end FlagAreas.Endpoint
