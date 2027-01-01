module

public import FlagAreas.Normal.Problem
public import FlagAreas.Berger.Completion

/-! Equivariance of the quotient Laplacian and the global diffusion. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

def act (A : Frame n) (W : FullFlag n) := flag (A * rep W)

variable (A : Frame n)

theorem act_flag (U : Frame n) : act A (flag U) = flag (A * U) := by
  obtain ⟨z,hz⟩ := (samePhases_iff U (rep (flag U))).mp ((flag_eq_iff _ _).mp (flag_rep _).symm)
  rw [act,hz,← mul_assoc,Symmetry.flag_phase]

theorem act_inv (W : FullFlag n) : act A⁻¹ (act A W) = W := by
  change act A⁻¹ (flag (A * rep W)) = W
  rw [act_flag,inv_mul_cancel_left,flag_rep]

theorem act_cont : Continuous (act A) := by
  apply (quotient_map n).continuous_iff.mpr
  simp only [Function.comp_def,act_flag]
  exact (flag_continuous n).comp (continuous_const.mul continuous_id)

theorem act_meas : Measurable (act A) := by
  apply measurable
  simp only [act_flag]
  exact (flag_measurable n).comp ((continuous_const.mul continuous_id).measurable)

variable {f : FullFlag n → ℂ}

theorem translate (h : Smooth f) : Smooth (f ∘ act A) := by
  refine ⟨Affine.move h.extensor A,Affine.move_smooth h.regular A,fun U => ?_⟩
  rw [Function.comp_apply,act_flag]
  exact h.eval (A*U)

theorem lap_translate (h : Smooth f) (W : FullFlag n) :
    (translate A h).laplacian W = h.laplacian (act A W) := by
  have E (U : Frame n) : Affine.move h.extensor A U = (f ∘ act A) (flag U) := by
    rw [Function.comp_apply,act_flag]
    exact h.eval (A*U)
  obtain ⟨U,rfl⟩ := flag_surjective W
  rw [(translate A h).lap_of_extension E,Affine.move_op,act_flag,h.lap_of_extension h.eval]

def moved (X : ℝ → Ω → FullFlag n) := fun t x => act A (X t x)

theorem Diffusion.move (p : Diffusion P ℱ X) : Diffusion P ℱ (moved A X) := by
  refine ⟨fun t => (act_meas A).comp (p.adapted t),
    p.paths.mono (fun _ hx => (act_cont A).comp_continuousOn hx),?_⟩
  intro f h
  have H := p.problem _ (translate A h)
  apply H.congr
  filter_upwards with x t ht
  exact ⟨rfl,congrArg (· / 2) (lap_translate A h _)⟩

theorem transitive (W : FullFlag n) (r : Fin n) :
    ∃ A : Frame n, act A W ∈ interior r := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Fin.pos r)
  let a := (Real.sqrt (n:ℝ))⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hz : Berger.OnSphere (fun _ : Fin n => (a:ℂ)) := by
    simp [Berger.OnSphere,Complex.norm_real,a,inv_pow,
      Real.sq_sqrt hn.le,hn.ne']
  obtain ⟨U,hu⟩ := Berger.completion r hz
  refine ⟨U * (rep W)⁻¹,?_⟩
  rw [act,inv_mul_cancel_right,in_chart]
  intro j
  rw [hu]
  exact Complex.ofReal_ne_zero.mpr ha.ne'

end FlagAreas.Normal
