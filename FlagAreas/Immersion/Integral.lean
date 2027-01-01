module

public import FlagAreas.Immersion.Transport

/-! A measurable past functional for the drift integral, exact on continuous paths. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Immersion

open FlagAreas.Normal FlagAreas.Construction
open scoped ENNReal

variable {n : ℕ} {F G : Mat n → ℂ} {H : Mat n}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n} {r : Fin n}
    {X : ℝ → Ω → FullFlag n} {W : FullFlag n}

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 k}
    {Y : ℝ → Γ → FullFlag n} {V' : ℝ → Γ → Frame n}
    {s t : ℝ} {A : Set Ω} {B : Set Γ} {w : Ω → ℝ≥0∞}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open PathArea FlagAreas.Construction.Dyadic

variable {K L : ℝ → Paths n → ℂ}

def regularize (K : ℝ → Paths n → ℂ) (u : ℝ) (z : Paths n) :=
  version (fun r => K r z) (max u 0)

def sumDrift (K : ℝ → Paths n → ℂ) (t : ℝ) (z : Paths n) :=
  ∫ u in Ioc (0:ℝ) t, regularize K u z

theorem Past.joint (h : Past K) : Measurable (Function.uncurry (regularize K)) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro k
  let f (z : ℕ × Paths n) := K (point k z.1) z.2
  have H : Measurable f := measurable_from_prod_countable_right fun i =>
    h.1 ⟨point k i,by unfold point; positivity⟩
  have hm : Measurable (fun z : ℝ × Paths n => idx k (max z.1 0)) := by
    unfold idx
    apply (show Monotone (Nat.floor : ℝ → ℕ) from Nat.floor_mono).measurable.comp
    fun_prop
  exact (H.comp (hm.prodMk measurable_snd)).stronglyMeasurable

theorem Past.integral (h : Past K) : Past (sumDrift K) := by
  constructor
  · intro t
    exact (h.joint.stronglyMeasurable.integral_prod_left'
      (μ := MeasureTheory.volume.restrict (Ioc 0 (t:ℝ)))).measurable
  intro t v w he
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  unfold regularize version
  simp only [max_eq_left hu.1.le]
  congr 1
  funext k
  have H := (sample_bounds k hu.1.le).1
  exact h.2 ⟨_,H.1⟩ v w fun s hs => he s (hs.trans (show (⟨_,H.1⟩ : ℝ≥0) ≤ t from
    NNReal.coe_le_coe.mp (H.2.trans hu.2)))

theorem sumDrift_eq (z : Paths n) (hc : ContinuousOn (fun u => K u z) (Ici 0))
    (t : ℝ≥0) : sumDrift K t z = accumulated K t z := by
  unfold sumDrift accumulated
  rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ t from t.val_nonneg)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  unfold regularize
  simp only [max_eq_left hu.1.le]
  exact ((hc u hu.1.le).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨sample_limit hu.1.le,Eventually.of_forall
      fun k => (sample_bounds k hu.1.le).1.1⟩)).limUnder_eq

def corrected (K L : ℝ → Paths n → ℂ) (t : ℝ) (z : Paths n) :=
  K t z - sumDrift L t z

theorem Past.corrected (h : Past K) (g : Past L) : Past (Immersion.corrected K L) :=
  ⟨fun t => (h.1 t).sub (g.integral.1 t),fun t v w he =>
    congrArg₂ (· - ·) (h.2 t v w he) (g.integral.2 t v w he)⟩

end FlagAreas.Immersion
