module

public import FlagAreas.Variation.Definite


/-! Nonconstant weights and nonsingular conditional area increments. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Variation

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {M : Mesh T} {r : Fin n} [IsProbabilityMeasure P]


open Gaussian Endpoint
open scoped FlagAreas.Normal

variable {X : ℝ → Ω → FullFlag n}

theorem sum_one (r : Fin n) (W : FullFlag n) : ∑ i, W.weights r i = 1 := by
  obtain ⟨V,rfl⟩ := flag_surjective W
  rw [flag_weights]
  exact weights_sum V r

theorem regular (p : Normal.Diffusion P ℱ X) (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r) :
    ∀ᵐ ω ∂P, RegularPath (fun s => flagWeights X r s ω) := by
  filter_upwards [p.paths,p.random_nonexit hi] with ω hw hn
  exact ⟨fun i => (Normal.weight_cont r i).comp_continuousOn hw,
    fun s hs => ⟨hn s hs,sum_one r _⟩⟩

theorem varies (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r) (j : Fin n) (ht : 0 < T) :
    ∀ᵐ ω ∂P, ∃ a ∈ Icc 0 T, flagWeights X r a ω j ≠ flagWeights X r 0 ω j := by
  obtain ⟨a,h⟩ := Immersion.reconstruct hn p hi
  let U := Immersion.recovered a r X
  have K : Inside P U r := h.projection.mono fun _ hx t ht => (hx t ht).1
  have H := polar h.cont h.problem K (standard_horizontal n) (fun V => horizontal_data V r)
  have he : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → massPath (rowPath U r) t x = flagWeights X r t x := by
    filter_upwards [h.projection] with x hx t ht
    rw [flagWeights,← (hx t ht).2.1,Geometry.projection,flag_weights]
    rfl
  let y (s : ℝ) (ω : Ω) := flagWeights X r s ω j
  have hb : RealBracket P y y (fun s ω => 4 * y s ω * (1 - y s ω)) := by
    apply (H.rr j j).replace
    filter_upwards [he] with x hx t ht'
    rw [hx t ht']
    simp [jointData,y]
  let M := Mesh.uniform T
  obtain ⟨k,_,hk⟩ := (hb T ht.le M).exists_seq_tendsto_ae
  filter_upwards [hk,regular p hi] with ω hm hw
  by_contra! e
  have hz (N : ℕ) : Stratonovich.bracket y y M N ω = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl' := Finset.mem_range.mp hl
    unfold y
    rw [e _ (M.mem ht.le hl'.le),e _ (M.mem ht.le (Nat.succ_le_of_lt hl')),sub_self,zero_mul]
  have heq : (∫ s in (0:ℝ)..T, 4 * y s ω * (1-y s ω)) = 0 :=
    tendsto_nhds_unique hm (tendsto_const_nhds.congr' (.of_forall fun i => (hz (k i)).symm))
  have he' : (∫ s in (0:ℝ)..T, 4 * y s ω * (1-y s ω)) =
      ∫ _s in (0:ℝ)..T, 4 * y 0 ω * (1-y 0 ω) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht.le] at hs
    unfold y
    dsimp only
    rw [e s hs]
  rw [he',intervalIntegral.integral_const,sub_zero,smul_eq_mul] at heq
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨l,hl⟩ := exists_ne j
  obtain ⟨hp,hs⟩ := hw.2 0 le_rfl
  have hp' : 0 < 1 - y 0 ω := by
    rw [show y 0 ω = flagWeights X r 0 ω j from rfl,← simplex_erase hs]
    exact Finset.sum_pos (fun i _ => hp i) ⟨l,Finset.mem_erase.mpr ⟨hl,Finset.mem_univ _⟩⟩
  exact (mul_pos ht (mul_pos (mul_pos (by norm_num) (hp j)) hp')).ne' heq


theorem moving_weight (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X) (r j : Fin n) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s < t →
      ∃ a ∈ Icc s t, ∃ b ∈ Icc s t, flagWeights X r a ω j ≠ flagWeights X r b ω j := by
  have H (q l : ℚ) : ∀ᵐ ω ∂P, 0 < (q : ℝ) → 0 < (l : ℝ) →
      ∃ a ∈ Icc 0 (l : ℝ), flagWeights X r (q+a) ω j ≠ flagWeights X r q ω j := by
    by_cases h : 0 < (q : ℝ) ∧ 0 < (l : ℝ)
    · let u : ℝ≥0 := ⟨q,h.1.le⟩
      have hi : ∀ᵐ ω ∂P, Normal.after u X 0 ω ∈ Normal.interior r := by
        filter_upwards [p.entrance] with ω hw
        rw [Normal.after,add_zero]
        exact hw q h.1 r
      filter_upwards [varies hn (p.restart u) hi j h.2] with ω hw _ _
      simp only [flagWeights,Normal.after,add_zero] at hw
      exact hw
    exact .of_forall fun _ hq hl => (h ⟨hq,hl⟩).elim
  filter_upwards [ae_all_iff.mpr (fun q => ae_all_iff.mpr (H q))] with ω hw s t hs ht
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ht
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn (sub_pos.mpr hq')
  obtain ⟨a,ha,he⟩ := hw q l (hs.trans_lt hq) hl
  exact ⟨q+a,⟨by linarith [ha.1],by linarith [ha.2]⟩,q,⟨hq.le,hq'.le⟩,he⟩

theorem flag_definite (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s < t →
      Definite (covariance 0 (flagWeights X r) t ω - covariance 0 (flagWeights X r) s ω) := by
  filter_upwards [regular p hi,moving_weight hn p r r] with ω hy hw s t hs ht
  apply definite hy _ hs ht
  intro a b ha hb
  obtain ⟨l,hl,k,hk,h⟩ := hw a b ha hb
  exact ⟨l,hl,k,hk,fun e => h (congrFun e r)⟩

end FlagAreas.Variation
