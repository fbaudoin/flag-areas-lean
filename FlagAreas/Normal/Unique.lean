module

public import FlagAreas.Normal.Separate

/-! Smooth invariant tests detect every continuous density on the quotient. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Normal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

theorem neighborhood (U : Frame n) {f : FullFlag n → ℝ}
    (hc : Continuous (fun V : Frame n => f (flag V))) (hp : 0 < f (flag U)) :
    ∃ δ > 0, ∀ V : Frame n, dist (gap U V) 0 < δ → 0 < f (flag V) := by
  let S := {V : Frame n | f (flag V) ≤ 0}
  have hs : IsCompact S := (isClosed_le hc continuous_const).isCompact
  let g (V : Frame n) := gap U V
  have hg : Continuous g := (gap_smooth U).continuous.comp continuous_subtypeVal
  have he : 0 ∉ g '' S := by
    rintro ⟨V,hV,h⟩
    change f (flag V) ≤ 0 at hV
    rw [gap_zero U V h] at hV
    exact hp.not_ge hV
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp ((hs.image hg).isClosed.isOpen_compl.mem_nhds he)
  refine ⟨δ,hd,fun V hV => lt_of_not_ge fun h => ?_⟩
  exact hδ (show g V ∈ Metric.ball 0 δ from hV) ⟨V,h,rfl⟩

theorem bump (U : Frame n) (b : ContDiffBump (0:ℝ)) (c : ℂ) :
    ∃ g : FullFlag n → ℂ, Smooth g ∧ ∀ V : Frame n, g (flag V) = ↑(b (gap U V)) * c := by
  let g (W : FullFlag n) := (↑(b (gap U (rep W))) : ℂ) * c
  have he (V : Frame n) : g (flag V) = ↑(b (gap U V)) * c := by
    unfold g
    rw [gap_eq U (flag_rep _)]
  refine ⟨g,⟨funextExtension⟩,he⟩
  where
    funextExtension : ∃ F : Mat n → ℂ, ContDiff ℝ 2 F ∧
        ∀ V : Frame n, F V = (↑(b (gap U (rep (flag V)))) : ℂ) * c :=
      ⟨fun M => (↑(b (gap U M)) : ℂ) * c,
        (Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (gap_smooth U))).mul contDiff_const,
        fun V => by rw [gap_eq U (flag_rep _)]⟩

theorem separate {d : FullFlag n → ℂ} (hd : Continuous (fun V : Frame n => d (flag V)))
    (h : ∀ {g}, Smooth g → (∫ V : Frame n, g (flag V) * d (flag V) ∂haar n) = 0)
    (U : Frame n) : d (flag U) = 0 := by
  by_contra hn
  let c := conj (d (flag U))
  let f (W : FullFlag n) := (c * d W).re
  have hc : Continuous (fun V : Frame n => f (flag V)) := (continuous_const.mul hd).re
  have hp : 0 < f (flag U) := by
    unfold f c
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hn
  obtain ⟨δ,hδ,he⟩ := neighborhood U hc hp
  let b : ContDiffBump (0:ℝ) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  obtain ⟨g,hg,hgv⟩ := bump U b c
  let k (V : Frame n) := g (flag V) * d (flag V)
  have hk : Continuous k := hg.continuous.mul hd
  have hr (V : Frame n) : (k V).re = b (gap U V) * f (flag V) := by
    unfold k f
    rw [hgv,mul_assoc,Complex.re_ofReal_mul]
  have h0 (V : Frame n) : 0 ≤ (k V).re := by
    rw [hr]
    by_cases hz : dist (gap U V) 0 < δ
    · exact mul_nonneg b.nonneg (he V hz).le
    rw [b.zero_of_le_dist (le_of_not_gt hz),zero_mul]
  have hu : (k U).re ≠ 0 := by
    rw [hr,gap_self,b.eventuallyEq_one.self_of_nhds,Pi.one_apply,one_mul]
    exact hp.ne'
  have H := integral_pos_of_integrable_nonneg_ne_zero hk.re (integrable hk).re h0 hu
  have hz : (∫ V, k V ∂haar n) = 0 := h hg
  erw [integral_re (integrable hk),hz] at H
  exact lt_irrefl _ H


theorem Weak.unique {f L : FullFlag n → ℂ} {h : Smooth f} (w : Weak h L) :
    L = h.laplacian := by
  funext W
  obtain ⟨U,rfl⟩ := flag_surjective W
  apply sub_eq_zero.mp
  apply separate (d := fun W => L W - h.laplacian W) (w.continuous.sub h.lap_cont) _ U
  intro g k
  have E := (w.test k).trans (k.integration_by_parts h).symm
  rw [integral_flag (f := fun W => g W * L W) (k.continuous.mul w.continuous),
      integral_flag (f := fun W => g W * h.laplacian W) (k.continuous.mul h.lap_cont)] at E
  simp only [mul_sub]
  rw [integral_sub (f := fun U => g (flag U) * L (flag U))
    (g := fun U => g (flag U) * h.laplacian (flag U))
    (integrable (k.continuous.mul w.continuous)) (integrable (k.continuous.mul h.lap_cont)),E,sub_self]

theorem exists_unique {f : FullFlag n → ℂ} (h : Smooth f) :
    ∃! L, Weak h L := ⟨h.laplacian,weak h,fun _ w => w.unique⟩

end FlagAreas.Normal
