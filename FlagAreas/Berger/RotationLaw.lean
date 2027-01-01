module

public import FlagAreas.Berger.Product

/-! Common Brownian rotation adds squared speeds in law. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}


open ProbabilityTheory

variable {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {B : ℝ≥0 → Γ → ℝ}
    {ℱ : Filtration ℝ≥0 m} {Z : ℝ → Ω → Row n}
    {s t b c d : ℝ} {A : Set (Ω × Γ)}

theorem Evolution.transfer {M N : ℕ → ℕ → ℝ → ℂ} {L : Form n}
    (h : Evolution L b s M) (he : ∀ i j t, s ≤ t → N i j t = M i j t) :
    Evolution L b s N := by
  refine ⟨fun i j => (h.cont i j).congr (fun t ht => he i j t ht),?_⟩
  intro i j t ht
  rw [he _ _ t ht.le,he _ _ t ht.le]
  exact (h.deriv i j t ht).congr_of_eventuallyEq
    ((eventually_gt_nhds ht).mono fun r hr => he _ _ _ hr.le)

theorem damp_le (u : ℝ) (ht : s ≤ t) : ‖damp s u t‖ ≤ 1 := by
  rw [damp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (sub_nonneg.mpr ht)

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem MomentProblem.rotated (p : MomentProblem b P ℱ Z)
    (h : IsPreBrownianReal B Q) (hm : ∀ t, Measurable (B t)) (he : d^2 = b^2 + c^2) :
    MomentProblem d (P.prod Q) (joint ℱ hm) (rotate Z B c) := by
  refine ⟨fun t ht => rotate_obs p hm ht,fun t ht => rotate_sphere p B ht,?_⟩
  intro s hs A ha L
  let F (y : Γ) (u t : ℝ) := wave u (B s.toNNReal y) * damp s u t
  let M (y : Γ) (i j : ℕ) (t : ℝ) :=
    moment P Z {x | (x,y) ∈ A} L i j t * F y ((i-j : ℝ)*c) t
  have H (y : Γ) : Evolution L d s (M y) := by
    refine (p.evolve s hs _ (left_event ha y) L).rotate (F := F y) he ?_ ?_
    · intro u
      exact continuousOn_const.mul (continuous_iff_continuousAt.mpr
        fun t => (damp_deriv s u t).continuousAt).continuousOn
    · intro u t _
      convert (damp_deriv s u t).const_mul (wave u (B s.toNNReal y)) using 1
      unfold F
      ring
  have mM (i j : ℕ) (t : ℝ) (ht : s ≤ t) : Measurable (fun y => M y i j t) := by
    exact (moment_meas p ((joint ℱ hm).le _ _ ha) L i j (hs.trans ht)).mul
      (((wave_cont _).measurable.comp (hm _)).mul measurable_const)
  have bM (i j : ℕ) : ∃ C : ℝ, ∀ y t, s ≤ t → ‖M y i j t‖ ≤ C := by
    obtain ⟨C,hC⟩ := moment_bound p L i j
    refine ⟨C,fun y t ht => ?_⟩
    simp only [M,F,norm_mul,wave_norm,one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (damp_le _ ht)).trans
      (hC _ t (hs.trans ht))
  apply (Evolution.average (Q := Q) H mM bM).transfer
  intro i j t ht
  have hi : Integrable (fun x => test L i j (Z t x)) P := by
    have hr := hs.trans ht
    obtain ⟨C,hC⟩ := sphere_compact.exists_bound_of_continuousOn
      (test_smooth L i j).continuous.continuousOn
    exact (integrable_const C).mono'
      ((test_smooth L i j).continuous.measurable.comp (p.meas hr)).aestronglyMeasurable
      ((p.sphere _ hr).mono fun _ hz => hC _ hz)
  simp only [moment,rotate,rotate_test]
  exact product_wave h hm hs ht ha hi _

omit [IsProbabilityMeasure P] in
theorem rotate_initial (h : IsPreBrownianReal B Q) (hZ : Measurable (Z 0)) :
    (P.prod Q).map (rotate Z B c 0) = P.map (Z 0) := by
  have E : rotate Z B c 0 =ᵐ[P.prod Q] (Z 0) ∘ Prod.fst := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h.eval_zero_ae_eq_zero] with z hz
    change B 0 z.2 = 0 at hz
    simp [rotate,hz,wave]
  rw [Measure.map_congr E,← Measure.map_map hZ measurable_fst,Measure.map_fst_prod,
    measure_univ,one_smul]

variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {R : Measure Ω'}
    [IsProbabilityMeasure R] {ℱ' : Filtration ℝ≥0 m'} {W : ℝ → Ω' → Row n}

/-- Equality on the path σ-algebra after adding an independent Brownian rotation.
Setting the base speed to zero gives the horizontal representation. -/
theorem rotation_law (p : Diffusion b P ℱ Z) (q : Diffusion d R ℱ' W)
    (h : IsPreBrownianReal B Q) (hm : ∀ t, Measurable (B t))
    (he : d^2 = b^2 + c^2) (hi : P.map (Z 0) = R.map (W 0)) :
    (P.prod Q).map (tracePath (rotate Z B c)) = R.map (tracePath W) :=
  (p.toMoments.rotated h hm he).law q.toMoments ((rotate_initial h (p.meas le_rfl)).trans hi)

theorem horizontal_rotation (p : Diffusion 0 P ℱ Z) (q : Diffusion d R ℱ' W)
    (h : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t))
    (hi : P.map (Z 0) = R.map (W 0)) :
    (P.prod Q).map (tracePath (rotate Z B d)) = R.map (tracePath W) :=
  rotation_law p q h.toIsPreBrownianReal hm (by ring) hi

end FlagAreas.Berger
