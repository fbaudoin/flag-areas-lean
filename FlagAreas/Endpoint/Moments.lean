module

public import FlagAreas.Endpoint.Functional
public import FlagAreas.Endpoint.Comparison

/-! The normalized transform is positive on the simplex. -/

open Filter Topology MeasureTheory Set Complex

@[expose] public noncomputable section

namespace FlagAreas.Endpoint

variable {n : ℕ} {u : Coord n} {M : Index n → ℝ → ℂ}

theorem positive_of_derivative {f g : ℝ → ℂ}
    (h : ∀ s ∈ Ici (0:ℝ), HasDerivWithinAt f (g s) (Ici 0) s)
    (hg : ∀ s ∈ Ici (0:ℝ), Positive (g s))
    (h₀ : Positive (f 0)) (t : ℝ) (ht : 0 ≤ t) : Positive (f t) := by
  have hr (s : ℝ) (hs : s ∈ Ici (0:ℝ)) :
      HasDerivWithinAt (reCLM ∘ f) (g s).re (Ici 0) s :=
    reCLM.hasFDerivAt.comp_hasDerivWithinAt s (h s hs)
  have hc : MonotoneOn (reCLM ∘ f) (Ici (0:ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun s hs =>
      (hr s hs).continuousWithinAt) (fun s hs => (hr s (interior_subset hs)).differentiableWithinAt.mono
        interior_subset) ?_
    intro s hs
    rw [((hr s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
    exact (hg s (interior_subset hs)).1
  have hi (s : ℝ) (hs : s ∈ Ici (0:ℝ)) :
      HasDerivWithinAt (imCLM ∘ f) ((fun _ => (0:ℝ)) s) (Ici 0) s := by
    have H : HasDerivWithinAt (imCLM ∘ f) (g s).im (Ici 0) s :=
      imCLM.hasFDerivAt.comp_hasDerivWithinAt s (h s hs)
    rwa [(hg s hs).2] at H
  have E := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hi
    (C := 0) (by simp) (show t ∈ Ici 0 from ht) (mem_Ici.mpr le_rfl)
  refine ⟨h₀.1.trans (hc (mem_Ici.mpr le_rfl) ht ht), ?_⟩
  simpa [h₀.2] using E

theorem System.positive (H : System u 0 M) (init : ∀ k, Positive (M k 0))
    (k : Index n) (t : ℝ) (ht : 0 ≤ t) : Positive (M k t) := by
  induction k using (measure degree).wf.induction generalizing t with
  | h k ih =>
    let d := loss u (degree k)
    let N (l : Index n) (s : ℝ) := M l s * ↑(Real.exp (d*s)) * 1
    have hN : System u (0-d) N := H.shift d 1
    have hp (s : ℝ) (hs : s ∈ Ici (0:ℝ)) : Positive (rhs u (0-d) N k s) := by
      have hh (i : Fin n) : Positive (N (lower k i) s * ↑(gain u k i)) := by
        by_cases hi : k i = 0
        · simp [gain,hi,Positive]
        have e := ih _ (lower_degree hi) s hs
        have hg : 0 ≤ gain u k i := by unfold gain; positivity
        unfold N
        simp only [Positive,mul_one,mul_re,mul_im,ofReal_re,ofReal_im,e.2,
          mul_zero,zero_mul,sub_zero,add_zero]
        exact ⟨mul_nonneg (mul_nonneg e.1 (Real.exp_pos _).le) hg,trivial⟩
      rw [rhs,show 0 - d + loss u (degree k) = 0 by unfold d; ring,
        ofReal_zero,mul_zero,sub_zero]
      exact ⟨by rw [re_sum]; exact Finset.sum_nonneg fun i _ => (hh i).1,
        by rw [im_sum]; exact Finset.sum_eq_zero fun i _ => (hh i).2⟩
    have E := positive_of_derivative (hN k) hp (by simpa [N] using init k) t ht
    simp only [Positive,N,mul_one,mul_re,mul_im,ofReal_re,ofReal_im,
      mul_zero,sub_zero,zero_add] at E
    exact ⟨nonneg_of_mul_nonneg_left E.1 (Real.exp_pos _),
      (mul_eq_zero.mp E.2).resolve_right (Real.exp_ne_zero _)⟩


structure Jacobi (u x : Coord n) (M : Index n → ℝ → ℂ) : Prop where
  system : System u 0 M
  start : ∀ k, M k 0 = ↑(power k x)

theorem Jacobi.positive {x : Coord n} (J : Jacobi u x M) (hx : ∀ i, 0 < x i)
    (k : Index n) (t : ℝ) (ht : 0 ≤ t) : Positive (M k t) := by
  apply J.system.positive _ k t ht
  intro l
  rw [J.start]
  exact ⟨by rw [ofReal_re,power]; exact Finset.prod_nonneg (fun i _ => pow_nonneg (hx i).le _), rfl⟩

theorem Jacobi.mass {x : Coord n} (J : Jacobi u x M) (t : ℝ) (ht : 0 ≤ t) :
    M 0 t = 1 := by
  have D (s : ℝ) (hs : s ∈ Ici (0:ℝ)) :
      HasDerivWithinAt (M 0) ((fun _ => (0:ℂ)) s) (Ici 0) s := by
    simpa [rhs,gain,loss,degree] using J.system 0 s hs
  have E := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le D
    (C := 0) (by simp) (show t ∈ Ici 0 from ht) (mem_Ici.mpr le_rfl)
  have he : M 0 t = M 0 0 := by symm; simpa [sub_eq_zero] using E
  rw [he,J.start]
  simp [power]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n} {x : Coord n} {a : State n} {b : ℝ}

def factor (u x : Coord n) (a : State n) (b t : ℝ) : ℂ :=
  ↑(Real.exp (b*t)) * (mode u x a)⁻¹

theorem normalized (H : System u b (moment P Y A u)) (hx : ∀ j, 0 < x j)
    (init : ∀ᵐ ω ∂P, Y 0 ω = x ∧ A 0 ω = a) :
    Jacobi u x (fun k t => moment P Y A u k t * factor u x a b t) := by
  constructor
  · simpa only [sub_self,factor,mul_assoc] using H.shift b (mode u x a)⁻¹
  · intro k
    rw [initial init, mixed_eq u k _ hx,factor,mul_zero,Real.exp_zero,ofReal_one,one_mul,
      mul_comm (mode _ _ _),mul_assoc,mul_inv_cancel₀ (show mode u x a ≠ 0 from Complex.exp_ne_zero _),mul_one]

end FlagAreas.Endpoint
