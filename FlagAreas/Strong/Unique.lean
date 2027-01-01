module

public import FlagAreas.Strong.Contract
public import FlagAreas.Construction.Limit

/-! Pathwise uniqueness for the matrix Itô equation. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Strong

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {B : Noise n Ω}
    {s t : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P]
    {c : Rates n}

open ProbabilityTheory

variable {a d R T : ℝ} {V : ℝ → Ω → Frame n}

theorem initial (p : ContinuousFrame P ℱ U) (T : ℝ) (hd : 0 ≤ d) :
    ∃ R : ℝ, 0 ≤ R ∧ Estimate P (obs U) T d R := by
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_subtypeVal (p := fun W : Mat n => W ∈ Matrix.unitaryGroup (Fin n) ℂ)).continuousOn
  refine ⟨K^2,sq_nonneg _,?_⟩
  intro L t ht
  have H (x) : ‖obs U L t x‖ ≤ ‖L‖ * K :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK (U t x) (mem_univ _)) (norm_nonneg _))
  have hi : MemLp (obs U L t) 2 P := MemLp.of_bound
    ((observed p L ht.1).mono (ℱ.le _) le_rfl).aestronglyMeasurable _ (ae_of_all _ H)
  refine ⟨hi,?_⟩
  refine (integral_mono hi.integrable_sq (integrable_const ((‖L‖*K)^2)) fun x => ?_).trans ?_
  · simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (H x) 2
  rw [integral_const,probReal_univ,one_smul,mul_pow,mul_comm]
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg hd ht.1))

theorem vanish (b : Brownian P ℱ B c) {Q : Data n Ω}
    (hm : ∀ L s, s ∈ Icc 0 T → Measurable[ℱ s.toNNReal] (Q L s))
    (hR : 0 ≤ R) (hd : 0 < d) (hd' : 4 * budget c a T ≤ d)
    (h : Estimate P Q T d R)
    (he : ∀ L s, s ∈ Icc 0 T →
      TendstoInMeasure P (update Q B a L (Mesh.uniform s)) atTop (Q L s))
    (L : Probe n) (ht : t ∈ Icc 0 T) : Q L t =ᵐ[P] 0 := by
  have H (k : ℕ) : Estimate P Q T d (R * (1/2)^k) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ,← mul_assoc,mul_one_div]
      intro L s hs
      exact Bound.limit (contract b (by positivity) hd hd' hm ih L hs _)
        (h L s hs).mem (he L s hs)
  have K := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have e := ge_of_tendsto (((K.const_mul R).mul_const (‖L‖^2)).mul_const (Real.exp (d*t)))
    (Eventually.of_forall fun k => (H k L t ht).le)
  simp only [mul_zero,zero_mul] at e
  have eq := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (Q L t x))
    (h L t ht).mem.integrable_sq).mp (le_antisymm e (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [eq] with x hx
  exact sq_eq_zero_iff.mp hx


theorem probe_unique (p : ContinuousFrame P ℱ U) (q : ContinuousFrame P ℱ V)
    (b : Brownian P ℱ B c) (u : Ito P U B a) (v : Ito P V B a)
    (e : U 0 =ᵐ[P] V 0) (L : Probe n) (ht : 0 ≤ t) :
    obs U L t =ᵐ[P] obs V L t := by
  let d := 4 * budget c a t + 1
  have hd : 0 < d := by have := budget_nonneg c a ht; unfold d; positivity
  obtain ⟨R,hR,h⟩ := initial p t hd.le
  obtain ⟨S,hS,k⟩ := initial q t hd.le
  have H : Estimate P (obs U - obs V) t d (2 * (R+S)) := by
    intro L s hs
    have hg := k L s hs
    have h' : Bound P (-obs V L s) (S * ‖L‖^2 * Real.exp (d*s)) :=
      ⟨hg.mem.neg,by simpa only [Pi.neg_apply,neg_sq] using hg.le⟩
    rw [sub_eq_add_neg]
    exact ((h L s hs).add h').mono (le_of_eq (by ring))
  have hm : ∀ L s, s ∈ Icc 0 t → Measurable[ℱ s.toNNReal] ((obs U - obs V) L s) :=
    fun L s hs => (observed p L hs.1).sub (observed q L hs.1)
  have he (L) (s) (hs : s ∈ Icc 0 t) :
      TendstoInMeasure P (update (obs U - obs V) B a L (Mesh.uniform s)) atTop
        ((obs U - obs V) L s) := by
    rw [difference]
    refine TendstoInMeasure.congr_right ?_
      (Driver.sub (updates p u L hs.1 _) (updates q v L hs.1 _))
    filter_upwards [e] with x hx
    simp only [Pi.sub_apply,obs,hx]
    ring
  filter_upwards [vanish b hm (by positivity) hd
    (by unfold d; linarith) H he L ⟨ht,le_rfl⟩] with x hx
  exact sub_eq_zero.mp hx

open Construction Construction.Dyadic

theorem pathwise (p : ContinuousFrame P ℱ U) (q : ContinuousFrame P ℱ V)
    (b : Brownian P ℱ B c) (u : Ito P U B a) (v : Ito P V B a)
    (e : U 0 =ᵐ[P] V 0) : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → U t x = V t x := by
  have H (t : ℝ) (ht : 0 ≤ t) : U t =ᵐ[P] V t := by
    have G (i j : Fin n) : ∀ᵐ x ∂P, U t x i j = V t x i j := by
      let L := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
      filter_upwards [probe_unique p q b u v e (Complex.reCLM.comp L) ht,
        probe_unique p q b u v e (Complex.imCLM.comp L) ht] with x hr hi
      exact Complex.ext hr hi
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (G i)] with x hx
    exact Subtype.ext (Matrix.ext hx)
  have E (k j : ℕ) := H (Dyadic.point k j) (by unfold Dyadic.point; positivity)
  filter_upwards [p.paths,q.paths,ae_all_iff.mpr fun k => ae_all_iff.mpr (E k)] with x hx hy he t ht
  have hs : Tendsto (fun k => sample k t) atTop (𝓝[Ici 0] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨sample_limit ht,.of_forall fun k => (sample_bounds k ht).1.1⟩
  apply tendsto_nhds_unique ((hx t ht).tendsto.comp hs)
  exact ((hy t ht).tendsto.comp hs).congr fun k => (he k (idx k t)).symm

end FlagAreas.Strong
