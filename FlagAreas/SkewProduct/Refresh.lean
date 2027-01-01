module

public import FlagAreas.Construction.Solution

/-! Replacing an unused coordinate of the product Brownian input. -/

open FlagAreas.Construction
open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.SkewProduct

variable {n : ℕ}


variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} [IsProbabilityMeasure Q]

def copies (n : ℕ) (Q : Measure Γ) := Measure.pi (fun _ : Fin n => Q)

instance : IsProbabilityMeasure (copies n Q) := by unfold copies; infer_instance

def refresh (i : Fin n) (z : (Fin n → Γ) × Γ) (j : Fin n) := if i = j then z.2 else z.1 j

theorem refresh_preserving (i : Fin n) :
    MeasurePreserving (refresh i) ((copies n Q).prod Q) (copies n Q) := by
  have hm : Measurable (refresh i (Γ := Γ)) := by
    apply Measurable.of_eval
    intro j
    by_cases h : i = j
    · simpa only [refresh,h,ite_true] using
        (measurable_snd : Measurable (Prod.snd : (Fin n → Γ) × Γ → Γ))
    · simpa only [refresh,h,ite_false] using!
        ((measurable_pi_apply j).comp (measurable_fst :
          Measurable (Prod.fst : (Fin n → Γ) × Γ → (Fin n → Γ))))
  refine ⟨hm,Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  let T (j : Fin n) := if i = j then univ else s j
  have E : refresh i ⁻¹' univ.pi s = univ.pi T ×ˢ s i := by
    ext z
    simp only [mem_preimage,Set.mem_pi,mem_univ,true_implies,mem_prod,refresh,T]
    constructor
    · intro h
      refine ⟨fun j => ?_,by simpa using h i⟩
      by_cases hj : i = j
      · simp [hj]
      · simpa [hj] using h j
    · rintro ⟨h,g⟩ j
      by_cases hj : i = j
      · subst j; simpa using g
      · simpa [hj] using h j
  have e : (∏ j, if i = j then Q (s j) else 1) = Q (s i) := by simp
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),E,Measure.prod_prod,copies,Measure.pi_pi,
    ← e,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : i = j <;> simp [T,hj]

theorem refresh_pair (P : Measure Ω) [IsProbabilityMeasure P] (i : Fin n) :
    MeasurePreserving (fun z : (Ω × (Fin n → Γ)) × Γ => (z.1.1,refresh i (z.1.2,z.2)))
      ((P.prod (copies n Q)).prod Q) (P.prod (copies n Q)) :=
  ((MeasurePreserving.id P).prod (refresh_preserving i)).comp
    (measurePreserving_prodAssoc _ _ _)

end FlagAreas.SkewProduct
