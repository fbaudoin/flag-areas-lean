module

public import FlagAreas.Gaussian.Potential
public import FlagAreas.Patching.Version

/-! The common polynomial test family for Fourier and damping factors. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching FlagAreas.Geometry FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n} {Z : ℝ → Ω → ℂ}
    {D : Directions n} {B : Cov n} {r : Fin n} {V : Frame n} {U : ℝ → Ω → Frame n}
    {u : Coord n} {b : ℝ} {k : Index n}

structure Paths (P : Measure Ω) (ℱ : Filtration ℝ≥0 m)
    (Y : ℝ → Ω → Coord n) (Z : ℝ → Ω → ℂ) : Prop where
  radial : Observed ℱ Y
  obs : Observed ℱ Z
  paths : ∀ᵐ ω ∂P, ContinuousOn (fun t => Y t ω) (Ici 0) ∧
    ContinuousOn (fun t => Z t ω) (Ici 0) ∧
    ∀ t, 0 ≤ t → ‖Z t ω‖ ≤ 1 ∧ ∀ j, Y t ω j ∈ Ioc (0 : ℝ) 1

def basis (u : Coord n) (Y : ℝ → Ω → Coord n) (Z : ℝ → Ω → ℂ)
    (k : Index n) (t : ℝ) (ω : Ω) :=
  Z t ω * mixed u k (Y t ω) 0

def action (u : Coord n) (b : ℝ) (Y : ℝ → Ω → Coord n) (Z : ℝ → Ω → ℂ)
    (k : Index n) (t : ℝ) (ω : Ω) :=
  rhs u b (fun l v => basis u Y Z l v ω) k t

theorem Paths.basis_obs (p : Paths P ℱ Y Z) (u : Coord n) (k : Index n) :
    Observed ℱ (basis u Y Z k) := by
  intro t ht
  have H : Measurable (fun x => mixed u k x 0) := by unfold mixed mode; fun_prop
  exact (p.obs t ht).mul (H.comp (p.radial t ht))

theorem Paths.action_obs (p : Paths P ℱ Y Z) (u : Coord n) (b : ℝ) (k : Index n) :
    Observed ℱ (action u b Y Z k) := by
  intro t ht
  have H (l : Index n) : Measurable[ℱ t.toNNReal] (basis u Y Z l t) := p.basis_obs u l t ht
  let _ := ℱ t.toNNReal
  unfold action rhs
  fun_prop

theorem Paths.cont (p : Paths P ℱ Y Z) (u : Coord n) :
    ∀ᵐ ω ∂P, ∀ k, ContinuousOn (fun t => basis u Y Z k t ω) (Ici 0) := by
  filter_upwards [p.paths] with ω hw k
  have hy : ∀ j, ContinuousOn (fun t => Y t ω j) (Ici 0) := continuousOn_pi.mp hw.1
  have hl (j : Fin n) := (hy j).log (fun t ht => ((hw.2.2 t ht).2 j).1.ne')
  have hz := hw.2.1
  unfold basis mixed mode
  fun_prop

theorem Paths.bound (p : Paths P ℱ Y Z) (u : Coord n) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ∀ k, ‖basis u Y Z k t ω‖ ≤ 1 := by
  filter_upwards [p.paths] with ω h t ht k
  rw [basis,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.2.2 t ht).1).trans
    (mixed_norm_le u k _ (h.2.2 t ht).2)

theorem Paths.bounded (p : Paths P ℱ Y Z) (u : Coord n) (b : ℝ) (k : Index n) :
    BoundedTest P (basis u Y Z k) (action u b Y Z k) := by
  refine ⟨fun t ht => ((p.basis_obs u k t ht).mono (ℱ.le _) le_rfl).aestronglyMeasurable,
    fun t ht => ((p.action_obs u b k t ht).mono (ℱ.le _) le_rfl).aestronglyMeasurable,?_,?_⟩
  · filter_upwards [p.cont u] with ω h
    unfold action rhs
    fun_prop
  · let c : ℂ := ↑(b + loss u (degree k))
    let g (i : Fin n) : ℂ := ↑(gain u k i)
    refine ⟨max 1 ((∑ i, ‖g i‖) + ‖c‖),le_trans zero_le_one (le_max_left _ _),?_⟩
    filter_upwards [p.bound u] with ω h t ht
    have H (l : Index n) (z : ℂ) : ‖basis u Y Z l t ω * z‖ ≤ ‖z‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (h t ht l)
    exact ⟨(h t ht k).trans (le_max_left _ _),
      (norm_sub_le _ _).trans ((add_le_add
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => H (lower k i) (g i)))
        (H k c)).trans (le_max_right _ _))⟩

structure Tests (P : Measure Ω) (ℱ : Filtration ℝ≥0 m)
    (Y : ℝ → Ω → Coord n) (Z : ℝ → Ω → ℂ) (u : Coord n) (b : ℝ)
    : Prop extends Paths P ℱ Y Z where
  test : ∀ k, LocalTest P ℱ (basis u Y Z k) (action u b Y Z k)


omit m in
theorem action_eq (B : Cov n) (u : Coord n) (k : Index n) {ω : Ω}
    (hx : ∀ j, 0 < Y t ω j) :
    action u (rate u + quadratic B u) Y Z k t ω =
      Z t ω * angularGenerator B (mixed u k) (Y t ω) 0 := by
  rw [angular_mixed u k _ B hx]
  simp only [action,rhs,basis,mul_sub,Finset.mul_sum,mul_assoc]

theorem local_congr {F G F' G' : ℝ → Ω → ℂ} {E : Type*} [MetricSpace E] {z : E}
    {X : ℝ → Ω → E} (h : LocalChart P ℱ X F G z)
    (he : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → F' t ω = F t ω ∧ G' t ω = G t ω) :
    LocalChart P ℱ X F' G' z := by
  obtain ⟨δ,f,g,hd,p,hb,hg,hf,hl⟩ := h
  refine ⟨δ,f,g,hd,p,hb,hg,hf,?_⟩
  filter_upwards [he,hl] with ω hx hy t ht hdist
  exact ⟨(hx t ht).1.trans (hy t ht hdist).1,(hx t ht).2.trans (hy t ht hdist).2⟩

end FlagAreas.Gaussian
