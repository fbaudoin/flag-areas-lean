module

public import FlagAreas.TwoPoint.Increment
public import Mathlib.Probability.ConditionalProbability

/-! Stability of the martingale problem and area sums after conditioning on a past event. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Dirichlet
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.TwoPoint

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {u x y : Coord n} {t : ℝ}
open scoped FlagAreas.Normal
open Mixture Area Construction

variable {μ : Measure (Frame n)} {E : Set (Pair n)} [IsProbabilityMeasure P]
open ProbabilityTheory
open scoped ENNReal

variable {B : Set Ω}

theorem martingale_event {M : ℝ≥0 → Ω → ℂ} (h : Martingale M ℱ P)
    (hb : MeasurableSet[ℱ 0] B) (hB : P B ≠ 0) : Martingale M ℱ (cond P B) := by
  have H (s : ℝ≥0) : Integrable (M s) (cond P B) :=
    (h.integrable s).restrict.smul_measure (ENNReal.inv_ne_top.mpr hB)
  refine ⟨h.stronglyAdapted,fun {s t} hst => EventuallyEq.symm ?_⟩
  apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (H t)
    (fun _ _ _ => (H s).integrableOn) _ (h.stronglyMeasurable s).aestronglyMeasurable
  intro S hs _
  rw [ProbabilityTheory.cond,Measure.restrict_smul,Measure.restrict_restrict (ℱ.le s S hs),
      integral_smul_measure,integral_smul_measure,h.setIntegral_eq hst
        (hs.inter (ℱ.mono (show 0 ≤ s from bot_le) _ hb))]

theorem event (p : Normal.Diffusion P ℱ X)
    (hb : MeasurableSet[ℱ 0] B) (hB : P B ≠ 0) : Normal.Diffusion (cond P B) ℱ X := by
  refine ⟨p.adapted,cond_absolutelyContinuous.ae_le p.paths,?_⟩
  intro f hf
  obtain ⟨τ,hτ,M,hM,e⟩ := p.problem f hf
  exact ⟨τ,cond_absolutelyContinuous.ae_le hτ,M,fun k => martingale_event (hM k) hb hB,
    cond_absolutelyContinuous.ae_le e⟩

omit [IsProbabilityMeasure P] in
theorem sums_event {Z : ℝ → Ω → Mat n} (h : AllSums P r Z A)
    (hB : P B ≠ 0) : AllSums (cond P B) r Z A := by
  intro T ht M a j ε hε
  have H := h T ht M a j ε hε
  have K := ENNReal.Tendsto.const_mul H (Or.inr (ENNReal.inv_ne_top.mpr hB))
  rw [mul_zero] at K
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds K (fun _ => bot_le)
  intro k
  exact mul_le_mul_right (Measure.restrict_le_self _) _

def rectangles (a b : MeasurableSpace Ω) : Set (Set Ω) :=
  {S | ∃ U V, MeasurableSet[a] U ∧ MeasurableSet[b] V ∧ S = U ∩ V}

omit m in
theorem generate (a b : MeasurableSpace Ω) :
    a ⊔ b = MeasurableSpace.generateFrom (rectangles a b) := by
  apply le_antisymm
  · apply sup_le
    · intro U hU
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨U,univ,hU,@MeasurableSet.univ Ω b,(inter_univ _).symm⟩
    intro V hV
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨univ,V,@MeasurableSet.univ Ω a,hV,(univ_inter _).symm⟩
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨U,V,hU,hV,rfl⟩
  let _ := a ⊔ b
  exact ((show a ≤ a ⊔ b from le_sup_left) _ hU).inter
    ((show b ≤ a ⊔ b from le_sup_right) _ hV)

omit m in
theorem rect_pi (a b : MeasurableSpace Ω) : IsPiSystem (rectangles a b) := by
  rintro _ ⟨U,V,hU,hV,rfl⟩ _ ⟨S,T,hS,hT,rfl⟩ _
  exact ⟨U ∩ S,V ∩ T,hU.inter hS,hV.inter hT,by ext; simp; tauto⟩

theorem on_sup {a b : MeasurableSpace Ω} (ha : a ≤ m) (hb : b ≤ m)
    {f g : Ω → ℂ} (hf : Integrable f P) (hg : Integrable g P)
    (h : ∀ B, MeasurableSet[a] B → P B ≠ 0 → (cond P B)[f | b] =ᵐ[cond P B] g)
    (hm : StronglyMeasurable[b] g) : P[f | a ⊔ b] =ᵐ[P] g := by
  have H (U V : Set Ω) (hu : MeasurableSet[a] U) (hv : MeasurableSet[b] V) :
      (∫ x in U ∩ V, g x ∂P) = ∫ x in U ∩ V, f x ∂P := by
    by_cases hz : P U = 0
    · have h0 := measure_mono_null (inter_subset_left (t := V)) hz
      simp [Measure.restrict_eq_zero.mpr h0]
    have hi : Integrable f (cond P U) :=
      hf.restrict.smul_measure (ENNReal.inv_ne_top.mpr hz)
    have K := setIntegral_condExp hb hi hv
    rw [setIntegral_congr_ae (hb _ hv) ((h U hu hz).mono fun _ hx _ => hx),
      ProbabilityTheory.cond,Measure.restrict_smul,Measure.restrict_restrict (hb _ hv),
      inter_comm V U,integral_smul_measure,integral_smul_measure] at K
    exact smul_right_injective ℂ (ENNReal.toReal_ne_zero.mpr
      ⟨ENNReal.inv_ne_zero.mpr (measure_ne_top _ _),ENNReal.inv_ne_top.mpr hz⟩) K
  have hall := H univ univ (@MeasurableSet.univ Ω a) (@MeasurableSet.univ Ω b)
  simp only [inter_univ,setIntegral_univ] at hall
  have hl := sup_le ha hb
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hl hf (fun _ _ _ => hg.integrableOn) _
    (hm.mono (show b ≤ a ⊔ b from le_sup_right)).aestronglyMeasurable
  intro E he _
  refine MeasurableSpace.induction_on_inter (m := a ⊔ b)
    (C := fun S _ => (∫ x in S, g x ∂P) = ∫ x in S, f x ∂P)
    (generate a b) (rect_pi a b) ?_ ?_ ?_ ?_ E he
  · simp
  · rintro _ ⟨U,V,hU,hV,rfl⟩
    exact H U V hU hV
  · intro S hS ih
    rw [setIntegral_compl (hl _ hS) hg,setIntegral_compl (hl _ hS) hf,hall,ih]
  intro F hd hF ih
  rw [integral_iUnion (fun i => hl _ (hF i)) hd hg.integrableOn,
    integral_iUnion (fun i => hl _ (hF i)) hd hf.integrableOn]
  exact tsum_congr ih

end FlagAreas.TwoPoint
