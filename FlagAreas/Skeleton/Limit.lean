module

public import FlagAreas.Skeleton.Finite

/-! Compactness simultaneously imposes the identities at all nonnegative times. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Construction
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Skeleton

variable {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
variable {P : Measure (Raw ℝ S)} [IsProbabilityMeasure P] {K : ℝ → Kernel S S}
  [∀ t, IsMarkovKernel (K t)] {s t a b : ℝ} {H : Raw ℝ S → ℝ} {f : S → ℝ} {r : ℝ}


structure Law (K : ℝ → Kernel S S) (z : S) (P : Measure (Raw ℝ S)) : Prop where
  start : ∀ g : S → ℝ, Continuous g → (∫ p, g (Raw.eval 0 p) ∂P) = g z
  property : ∀ s t, 0 ≤ s → s ≤ t →
    ∀ f r, Mode K f r → ∀ H, Test s H → value P H f r t = value P H f r s

theorem exists_law (K : ℝ → Kernel S S) [∀ t, IsMarkovKernel (K t)] (z : S) :
    ∃ P : ProbabilityMeasure (Raw ℝ S), Law K z P := by
  let J (D : Finset ℝ) := D.filter (fun i => 0 < i)
  choose μ hμ using fun D => finite K z (J D) (fun i hi => (Finset.mem_filter.mp hi).2)
  obtain ⟨P,_,hP⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := μ) (by simp)
  obtain ⟨l,hl,h⟩ := mapClusterPt_iff_ultrafilter.mp hP
  have E (F : Raw ℝ S → ℝ) (hf : Continuous F) :
      Tendsto (fun D => ∫ p, F p ∂(μ D : Measure _)) l (𝓝 (∫ p, F p ∂(P : Measure _))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
      (BoundedContinuousFunction.mkOfCompact ⟨F,hf⟩)
  have he (t : ℝ) (ht : 0 ≤ t) : ∀ᶠ D in (l : Filter (Finset ℝ)), t ∈ insert (0:ℝ) (J D) := by
    filter_upwards [hl (eventually_ge_atTop ({t} : Finset ℝ))] with D hD
    rcases ht.eq_or_lt with rfl|ht
    · simp
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hD (by simp),ht⟩)
  refine ⟨P,?_,?_⟩
  · intro g hg
    apply tendsto_nhds_unique (E (fun p => g (Raw.eval 0 p)) (by fun_prop))
    exact tendsto_const_nhds.congr' (.of_forall fun D => ((hμ D).start g hg).symm)
  intro s t hs ht f r hf G hG
  have F (a : ℝ) : Tendsto (fun D => value (μ D) G f r a) l (𝓝 (value P G f r a)) :=
    E _ (hG.continuous.mul (continuous_const.mul (hf.cont.comp (Raw.continuous_eval a))))
  apply tendsto_nhds_unique (F t)
  apply (F s).congr'
  filter_upwards [he s hs,he t (hs.trans ht)] with D h₁ h₂
  exact ((hμ D).property s h₁ t h₂ ht f r hf G hG).symm

end FlagAreas.Skeleton
