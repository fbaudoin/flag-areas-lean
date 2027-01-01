module

public import FlagAreas.Endpoint.Generator

/-! The mixed transform satisfies a closed triangular system of ODEs. -/

open Filter Topology MeasureTheory Set Complex Function
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Endpoint

variable {Ω : Type*} [m : MeasurableSpace Ω] {n : ℕ}
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 m}
  {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}

variable (u : Coord n) (k : Index n)

theorem mixed_smooth (p : Coord n × Coord n) (h : ∀ j, 0 < p.1 j) :
    ContDiffAt ℝ 2 (uncurry (mixed u k)) p := by
  have h₁ : ContDiffAt ℝ 2 (fun z : Coord n × Coord n => (z.1, (0 : Coord n))) p := by fun_prop
  have h₂ : ContDiffAt ℝ 2 (fun z : Coord n × Coord n => ((1 : Coord n), z.2)) p := by fun_prop
  exact ((mode_smooth (freq u k) (p.1,0) h).comp p h₁).mul
    ((mode_smooth u (1,p.2) (by simp)).comp p h₂)

theorem mixed_norm_le {x : Coord n} (a : Coord n) (hx : ∀ j, x j ∈ Ioc (0 : ℝ) 1) :
    ‖mixed u k x a‖ ≤ 1 := by
  rw [mixed,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mode_norm_le (freq u k) _ 0 hx)).trans
    (mode_norm_le u 1 a (by simp))

theorem mixed_meas (p : InteriorPaths P Y A) (t : ℝ) :
    Measurable (fun ω => mixed u k (Y t ω) (A t ω)) := by
  have hr := p.radial t
  have ha := p.angle t
  unfold mixed mode
  fun_prop

theorem bounded (p : InteriorPaths P Y A) (B : Angular n) :
    BoundedTest P (fun t ω => mixed u k (Y t ω) (A t ω))
      (fun t ω => angularGenerator B (mixed u k) (Y t ω) (A t ω)) := by
  let c : ℂ := ↑(rate u + quadratic B u + loss u (degree k))
  let g (i : Fin n) : ℂ := ↑(gain u k i)
  let F (l : Index n) (t : ℝ) (ω : Ω) := mixed u l (Y t ω) (A t ω)
  refine ⟨fun t _ => (mixed_meas u k p t).aestronglyMeasurable, ?_, ?_, ?_⟩
  · intro t ht
    have hm (l : Index n) : Measurable (F l t) := mixed_meas u l p t
    have h : Measurable fun ω =>
        (∑ i, F (lower k i) t ω * g i) - F k t ω * c := by fun_prop
    apply h.aestronglyMeasurable.congr
    filter_upwards [p.paths] with ω hw
    exact (angular_mixed u k _ B (fun j => (hw.2.2 t ht j).1)).symm
  · filter_upwards [p.paths] with ω hw
    have hc (l : Index n) : ContinuousOn (fun t => F l t ω) (Ici 0) := by
      have hl (j : Fin n) := (hw.1 j).log (fun t ht => (hw.2.2 t ht j).1.ne')
      have ha := hw.2.1
      unfold F mixed mode
      fun_prop
    have h : ContinuousOn (fun t =>
        (∑ i, F (lower k i) t ω * g i) - F k t ω * c) (Ici 0) := by fun_prop
    exact h.congr fun t ht => angular_mixed u k _ B (fun j => (hw.2.2 t ht j).1)
  · refine ⟨max 1 ((∑ i, ‖g i‖) + ‖c‖), le_trans zero_le_one (le_max_left _ _), ?_⟩
    filter_upwards [p.paths] with ω hw
    intro t ht
    have hb (l : Index n) (z : ℂ) : ‖F l t ω * z‖ ≤ ‖z‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (mixed_norm_le u l _ (hw.2.2 t ht))
    refine ⟨(mixed_norm_le u k _ (hw.2.2 t ht)).trans (le_max_left _ _), ?_⟩
    rw [angular_mixed u k _ B (fun j => (hw.2.2 t ht j).1)]
    exact (norm_sub_le _ _).trans ((add_le_add
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb (lower k i) (g i)))
      (hb k c)).trans (le_max_right _ _))


variable [IsProbabilityMeasure P]

def moment (P : Measure Ω) (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n)
    (u : Coord n) (k : Index n) (t : ℝ) :=
  ∫ ω, mixed u k (Y t ω) (A t ω) ∂P

def rhs (u : Coord n) (b : ℝ) (M : Index n → ℝ → ℂ) (k : Index n) (t : ℝ) :=
  (∑ i, M (lower k i) t * ↑(gain u k i)) - M k t * ↑(b + loss u (degree k))

def System (u : Coord n) (b : ℝ) (M : Index n → ℝ → ℂ) : Prop :=
  ∀ k t, 0 ≤ t → HasDerivWithinAt (M k) (rhs u b M k t) (Ici 0) t

theorem integrable_mixed (p : InteriorPaths P Y A) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω => mixed u k (Y t ω) (A t ω)) P :=
  (integrable_const (1 : ℝ)).mono' (mixed_meas u k p t).aestronglyMeasurable
    (p.paths.mono fun _ω h => mixed_norm_le u k _ (h.2.2 t ht))

theorem integral_generator (p : InteriorPaths P Y A) (B : Angular n)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ ω, angularGenerator B (mixed u k) (Y t ω) (A t ω) ∂P) =
      rhs u (rate u + quadratic B u) (moment P Y A u) k t := by
  let F (i : Fin n) (ω : Ω) := mixed u (lower k i) (Y t ω) (A t ω) * ↑(gain u k i)
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (F i) P :=
    (integrable_mixed u _ p t ht).mul_const _
  let c : ℂ := ↑(rate u + quadratic B u + loss u (degree k))
  calc
    _ = ∫ ω, (∑ i, F i ω) - mixed u k (Y t ω) (A t ω) * c ∂P :=
      integral_congr_ae (p.paths.mono fun ω h =>
        angular_mixed u k _ B (fun j => (h.2.2 t ht j).1))
    _ = _ := by
      rw [integral_sub (integrable_finsetSum _ hi) ((integrable_mixed u k p t ht).mul_const c),
        integral_finsetSum _ hi]
      simp only [rhs,F,moment,integral_mul_const,c]

theorem system_of_angular (p : InteriorPaths P Y A) {B : Angular n}
    (h : AngularProblem B P ℱ Y A) :
    System u (rate u + quadratic B u) (moment P Y A u) := by
  intro l t ht
  rw [← integral_generator u l p B t ht]
  exact (h _ (mixed_smooth u l)).dynkin (bounded u l p B) t ht

end FlagAreas.Endpoint
