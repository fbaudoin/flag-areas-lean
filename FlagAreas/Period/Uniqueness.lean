module

public import FlagAreas.Period.Fold

/-! Uniqueness for integrable functions on the torus, by density of characters. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral
open FlagAreas.Bridge UnitAddTorus

@[expose] public noncomputable section

namespace FlagAreas.Period

variable {n : ℕ} {x y : Coord n} {b t : ℝ}

variable {f g : Torus n → ℂ}

theorem int_test (hi : Integrable f) (p : C(Torus n, ℂ)) :
    Integrable (fun u => f u * p u) :=
  hi.mul_bdd p.continuous.aestronglyMeasurable (.of_forall fun _ => p.norm_coe_le_norm _)

theorem all_tests (hi : Integrable f)
    (h : ∀ k, ∫ u, f u * mFourier k u = 0) (p : C(Torus n, ℂ)) : ∫ u, f u * p u = 0 := by
  let L : C(Torus n, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∫ u, f u * g u
      map_add' := fun g q => by
        simp only [add_apply,mul_add]
        exact integral_add (int_test hi g) (int_test hi q)
      map_smul' := fun c g => by
        simp only [smul_apply,smul_eq_mul,RingHom.id_apply,
          mul_left_comm _ c, integral_const_mul] }
  have hb (g : C(Torus n, ℂ)) : ‖L g‖ ≤ (∫ u, ‖f u‖) * ‖g‖ := by
    rw [← integral_mul_const]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono (int_test hi g).norm (hi.norm.mul_const _)
    intro u
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (norm_nonneg _)
  let A := L.mkContinuous _ hb
  have H : Submodule.span ℂ (range (mFourier (d := Fin n))) ≤ A.ker := by
    rw [Submodule.span_le]
    rintro _ ⟨k,rfl⟩
    exact h k
  have K := Submodule.topologicalClosure_minimal _ H A.isClosed_ker
  rw [span_mFourier_closure_eq_top] at K
  exact K (show p ∈ (⊤ : Submodule ℂ C(Torus n, ℂ)) from trivial)

theorem tests_zero (hi : Integrable f)
    (h : ∀ p : C(Torus n, ℂ), ∫ u, f u * p u = 0) : f =ᵐ[volume] 0 := by
  apply ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hi
  intro s hs
  let g (j : ℕ) : C(Torus n, ℂ) :=
    ⟨fun u => ↑((hs.apprSeq j u : ℝ)),by fun_prop⟩
  have H : Tendsto (fun j => ∫ u, f u * g j u) atTop (𝓝 (∫ u, s.indicator f u)) := by
    refine tendsto_integral_of_dominated_convergence (fun u => ‖f u‖)
      (fun j => (int_test hi (g j)).1) hi.norm ?_ ?_
    · intro j
      filter_upwards with u
      rw [norm_mul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      simpa [g] using HasOuterApproxClosed.apprSeq_apply_le_one hs j u
    · filter_upwards with u
      have K := tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hs) u
      have M := ((Complex.continuous_ofReal.tendsto _).comp (NNReal.tendsto_coe.mpr K)).const_mul (f u)
      by_cases hu : u ∈ s <;> simpa [g,Function.comp_def,hu] using M
  rw [← integral_indicator hs.measurableSet]
  exact tendsto_nhds_unique H (tendsto_const_nhds.congr fun j => (h (g j)).symm)

theorem unique (hf : Integrable f) (hg : Integrable g)
    (h : ∀ k, ∫ u, f u * mFourier k u = ∫ u, g u * mFourier k u) : f =ᵐ[volume] g := by
  have he (k : WindingIndex n) : ∫ u, (f-g) u * mFourier k u = 0 := by
    simp only [Pi.sub_apply,sub_mul]
    rw [integral_sub (int_test hf _) (int_test hg _),h,sub_self]
  filter_upwards [tests_zero (hf.sub hg) (all_tests (hf.sub hg) he)] with u hu
  exact sub_eq_zero.mp hu

end FlagAreas.Period
