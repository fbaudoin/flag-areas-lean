module

public import FlagAreas.JacobiProcess.Continuity

/-! A continuous adapted Jacobi process starting anywhere in the closed simplex. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}


open FlagAreas.Construction
open scoped NNReal
open SimplexJacobi (raw raw_cont)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Point n} {z : Point n}

structure Motion (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (X : ℝ → Ω → Point n)
    (u : Shape (n+1)) (z : Point n) : Prop where
  start : ∀ᵐ ω ∂P, X 0 ω = z
  adapted : ∀ s : ℝ≥0, Measurable[ℱ s] (X s)
  paths : ∀ ω, ContinuousOn (fun t => X t ω) (Ici 0)
  markov : ∀ (s : ℝ≥0) (t : ℝ), (s:ℝ) ≤ t → ∀ A, MeasurableSet[ℱ s] A →
    (P.restrict A).map (X t) = (((P.restrict A).map (X s)).compProd (kernel u z (t-s))).snd

theorem construct (u : Shape (n+1)) (z : Point n) :
    ∃ (P : ProbabilityMeasure (Raw ℝ (Point n))) (X : ℝ → Raw ℝ (Point n) → Point n),
      Motion P (history P) X u z := by
  obtain ⟨P,hP⟩ := Skeleton.exists_law (kernel u z) z
  obtain ⟨Y,hY⟩ := version hP
  refine ⟨P,Y,?_,fun s => hY.adapted s.2 le_rfl,hY.cont,?_⟩
  · filter_upwards [hP.initial,hY.eq 0 le_rfl] with p hp he
    exact he.symm.trans hp
  intro s t ht A ha
  have H (v : ℝ) (hv : 0 ≤ v) :
      ((P : Measure _).restrict A).map (Y v) = ((P : Measure _).restrict A).map (Raw.eval v) :=
    Measure.map_congr (ae_restrict_of_ae (hY.eq v hv).symm)
  rw [H t (s.2.trans ht),H s s.2]
  exact conditional hP ht ha

omit [IsProbabilityMeasure P] in
theorem Motion.meas (h : Motion P ℱ X u z) (ht : 0 ≤ t) : Measurable (X t) :=
  (h.adapted ⟨t,ht⟩).mono (ℱ.le _) le_rfl

theorem Motion.law (h : Motion P ℱ X u z) (ht : 0 ≤ t) :
    P.map (X t) = kernel u z t z := by
  have H := h.markov 0 t ht univ MeasurableSet.univ
  simp only [Measure.restrict_univ,NNReal.coe_zero,sub_zero] at H
  rw [Measure.map_congr (show X 0 =ᵐ[P] fun _ => z from h.start),Measure.map_const,
    measure_univ,one_smul,Measure.snd_compProd] at H
  rw [H]
  ext B hB
  rw [Measure.bind_apply hB (Kernel.measurable _).aemeasurable,lintegral_dirac]

theorem Motion.marginal (h : Motion P ℱ X u z) (ht : 0 ≤ t) :
    P.map (fun ω => (X t ω).val) = transition u t z.val := by
  change P.map (Subtype.val ∘ X t) = _
  rw [← Measure.map_map measurable_subtypeVal (h.meas ht),h.law ht]
  change ((transition u t z.val).map (fixPoint z)).map Subtype.val = _
  rw [Measure.map_map measurable_subtypeVal (fix_meas z)]
  exact (Measure.map_congr (show Subtype.val ∘ fixPoint z =ᵐ[transition u t z.val] id from
    fix_ae u z z t)).trans Measure.map_id

end FlagAreas.JacobiProcess
