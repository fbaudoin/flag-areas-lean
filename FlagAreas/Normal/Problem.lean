module

public import FlagAreas.Normal.Topology

/-! The global martingale problem on the compact flag quotient. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

def Problem (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (X : ℝ → Ω → FullFlag n) : Prop :=
  ∀ (f : FullFlag n → ℂ) (h : Smooth f),
    LocalTest P ℱ (fun t x => f (X t x)) (fun t x => h.laplacian (X t x) / 2)

structure Diffusion (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (X : ℝ → Ω → FullFlag n) : Prop where
  adapted : ∀ t : ℝ≥0, Measurable[ℱ t] (X t)
  paths : ∀ᵐ x ∂P, ContinuousOn (fun t => X t x) (Ici 0)
  problem : Problem P ℱ X

theorem Problem.weak_test (p : Problem P ℱ X) {f L : FullFlag n → ℂ} {h : Smooth f}
    (w : Weak h L) :
    LocalTest P ℱ (fun t x => f (X t x)) (fun t x => L (X t x) / 2) := by
  rw [w.unique]
  exact p f h

theorem from_lift (p : Affine.Problem P ℱ U)
    (he : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → projection U t x = X t x) :
    Problem P ℱ X := by
  intro f h
  apply (p _ h.regular h.basic).congr
  filter_upwards [he] with x hx t ht
  rw [← hx t ht,projection,h.eval,h.lap_of_extension h.eval]
  exact ⟨rfl,by ring⟩

theorem from_affine [IsProbabilityMeasure P] (p : FlagDiffusion P ℱ r X) : Problem P ℱ X :=
  from_lift (Affine.problem p) ((Affine.lift_spec p).mono fun _ hx t ht => (hx t ht).2.1)

theorem project {D : Directions n} (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hd : D = direction ∨ D = horizontalDir) : Diffusion P ℱ (projection U) := by
  refine ⟨fun t => (Symmetry.flag_adapted p t.2).mono (ℱ.mono Real.toNNReal_coe.le) le_rfl,
    p.paths.mono (fun _ hx => (flag_continuous n).comp_continuousOn hx),
    from_lift (U := U) ?_ (.of_forall fun _ _ _ => rfl)⟩
  intro F h hi
  rcases hd with rfl|rfl
  · exact hp F h
  apply (hp F h).congr
  filter_upwards with x t ht
  have E := lap_full hi (U t x)
  unfold lap at E
  exact ⟨rfl,(mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) E).symm⟩

theorem Problem.barrier (p : Problem P ℱ X) (r j : Fin n) (δ : ℝ) (hd : 0 < δ) :
    LocalTest P ℱ (fun t x => FlagAreas.barrier δ ((X t x).weights r j))
      (fun t x => radialGenerator (n - 1 : ℝ) (FlagAreas.barrier δ) ((X t x).weights r j)) := by
  let f (W : FullFlag n) := (FlagAreas.barrier δ (W.weights r j):ℂ)
  have he (V : Frame n) : matrixBarrier r j δ V = f (flag V) := by
    unfold f
    rw [flag_weights]
    rfl
  have h : Smooth f := ⟨_,matrixBarrier_smooth r j hd,he⟩
  have E (W : FullFlag n) : h.laplacian W / 2 =
      (radialGenerator (n - 1 : ℝ) (FlagAreas.barrier δ) (W.weights r j) : ℂ) := by
    obtain ⟨U,rfl⟩ := flag_surjective W
    rw [h.lap_of_extension he,flag_weights,matrixBarrier_op (fun V => unitary_data V r) U j hd]
    ring
  have H := p f h
  simp_rw [E] at H
  exact LocalTest.of_complex H

theorem Diffusion.nonexit [IsProbabilityMeasure P] (p : Diffusion P ℱ X)
    (hn : 2 ≤ n) (hw : W ∈ interior r) (init : ∀ᵐ x ∂P, X 0 x = W) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → X t x ∈ interior r := by
  have hd : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have pos (j : Fin n) : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → 0 < (X t x).weights r j := by
    refine radial_nonexit (Y := fun t x => (X t x).weights r j) hd (hw j)
      (init.mono fun _ hx => by rw [hx]) ?_ (p.problem.barrier r j)
    filter_upwards [p.paths] with x hx
    refine ⟨(weight_cont r j).comp_continuousOn hx,fun t _ => ?_⟩
    obtain ⟨V,hV⟩ := flag_surjective (X t x)
    rw [← hV,flag_weights]
    exact weights_mem _ _ _
  exact (ae_all_iff.mpr pos).mono fun _ hx t ht j => hx j t ht

end FlagAreas.Normal
