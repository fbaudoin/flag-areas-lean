module

public import FlagAreas.Return.History

/-! Reversal of the last half of the motion weighted by a further return density. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Return

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge Spectral
open scoped FlagAreas.Normal
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}


variable {A : Set (Pinned.Path n)} {E : Set (ℝ≥0 → Row n)} {D : Set (Row n)}
    [IsProbabilityMeasure R]
open Doob (Past history observed)


open Doob (Dual advance)
open Uniqueness (slice slice_pi generate)

def weight (b t : ℝ) (z : Row n) (γ : Pinned.Path n) :=
  Doob.density b t z (position (t+t) γ)

def tilt (b t : ℝ) (z : Row n) (R : Measure (Pinned.Path n)) :=
  R.withDensity (weight b t z)

theorem weight_meas (hn : 0 < n) (b t : ℝ) (z : Row n) :
    Measurable (weight b t z) :=
  (Doob.left_meas hn b t z).comp (Doob.pos_meas _)

theorem init (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (ht : 0 < t) :
    Dual R t (t+t) univ univ (weight b t z) (Doob.density b t z) := by
  refine ⟨⟨univ,MeasurableSet.univ,rfl⟩,MeasurableSet.univ,Doob.left_meas (by omega) _ _ _,
    fun f hf => ?_,fun D _ => by rw [inter_univ];rfl⟩
  rw [Measure.restrict_univ,← lintegral_map hf (Doob.pos_meas t),Doob.law hn hb ht.le hz p,
    Doob.transition,ite_eq_left ⟨ht,hz⟩,lintegral_withDensity_eq_lintegral_mul _
      (Doob.left_meas (by omega) _ _ _) hf]
  rfl

theorem finish {B : Set (Pinned.Path n)} {f : Row n → ℝ≥0∞}
    (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (ht : 0 < t)
    (h : Dual R (t+t) t A B (weight b t z) f) :
    tilt b t z R A = tilt b t z R B := by
  have H := h.reverse univ (show Past t _ from ⟨univ,MeasurableSet.univ,rfl⟩)
  rw [univ_inter,Measure.restrict_univ,← lintegral_map h.meas (Doob.pos_meas t),
    Doob.law hn hb ht.le hz p,Doob.transition,ite_eq_left ⟨ht,hz⟩,
    lintegral_withDensity_eq_lintegral_mul _ (Doob.left_meas (by omega) _ _ _) h.meas] at H
  rw [tilt,withDensity_apply _ h.past.meas,withDensity_apply _ h.event,H,
    show weight b t z = fun γ => Doob.density b t z (position (t+t) γ) from rfl,
    h.forward _ (Doob.left_meas (by omega) _ _ _)]
  exact lintegral_congr fun _ => mul_comm _ _

def offset (t : ℝ) (i : ℝ≥0) := min t (i:ℝ)
def forward (t : ℝ) (γ : Pinned.Path n) (i : ℝ≥0) := position (t + offset t i) γ
def backward (t : ℝ) (γ : Pinned.Path n) (i : ℝ≥0) := position (t+t - offset t i) γ

theorem cylinder (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (ht : 0 < t)
    {S : Finset ℝ≥0} {F : ℝ≥0 → Set (ℝ≥0 → Row n)}
    (hf : ∀ i ∈ S, F i ∈ slice (Row n) i) :
    let a := offset t (S.sup id)
    let E := ⋂ i ∈ S, F i
    ∃ f, Dual R (t+a) (t+t-a) (forward t ⁻¹' E) (backward t ⁻¹' E) (weight b t z) f := by
  induction S using Finset.induction_on_max with
  | empty =>
    have e : offset t ⊥ = 0 := min_eq_right ht.le
    simp only [Finset.sup_empty,Finset.notMem_empty,iInter_of_empty,iInter_univ,preimage_univ,
      e,add_zero,sub_zero]
    exact ⟨_,init hn hb p hz ht⟩
  | insert i S hlt ih =>
    have hf' : ∀ j ∈ S, F j ∈ slice (Row n) j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hle : S.sup id ≤ i := Finset.sup_le fun j hj => (hlt j hj).le
    obtain ⟨D,hD,eq⟩ := hf i (Finset.mem_insert_self _ _)
    obtain ⟨f,h⟩ := ih hf'
    have h1 := le_min ht.le (S.sup id).val_nonneg
    have h2 := min_le_left t (i:ℝ)
    have h3 : offset t (S.sup id) ≤ offset t i := min_le_min_left t hle
    unfold offset at h3
    obtain ⟨g,G⟩ := h.move hn hb p (add_nonneg ht.le h1)
      (v := t+t-offset t i) (by unfold offset;linarith) (t := t+offset t i)
      (by unfold offset;linarith) (by ring)
    simp only [Finset.sup_insert,id_eq,sup_eq_left.mpr hle,Finset.set_biInter_insert,
      ← eq,preimage_inter]
    exact ⟨_,G.observe (add_nonneg ht.le (le_min ht.le i.val_nonneg)) (by unfold offset;linarith) hD⟩


omit [IsProbabilityMeasure R] in
theorem tilt_bounds (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (ht : 0 < t) :
    ∃ c C : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ C ≠ ∞ ∧ ∀ A, MeasurableSet A →
      c * R A ≤ tilt b t z R A ∧ tilt b t z R A ≤ C * R A := by
  obtain ⟨c,C,hc,_,_,h⟩ := GlobalHeat.bounds hn hb ht
  refine ⟨ENNReal.ofReal c,ENNReal.ofReal C,ENNReal.ofReal_pos.mpr hc,ENNReal.ofReal_ne_top,
    ENNReal.ofReal_ne_top,?_⟩
  intro A hA
  have H : ∀ᵐ γ ∂R.restrict A, ENNReal.ofReal c ≤ weight b t z γ ∧
      weight b t z γ ≤ ENNReal.ofReal C := by
    filter_upwards [ae_restrict_of_ae (Doob.regular_ae p (t+t))] with γ hγ
    have H := h _ _ hz.2 hγ.2
    rw [GlobalHeat.regular_formula hn hb ht hz hγ] at H
    exact ⟨ENNReal.ofReal_le_ofReal H.1,ENNReal.ofReal_le_ofReal H.2⟩
  rw [tilt,withDensity_apply _ hA,← setLIntegral_const,← setLIntegral_const]
  exact ⟨lintegral_mono_ae (H.mono fun _ h => h.1),lintegral_mono_ae (H.mono fun _ h => h.2)⟩

theorem forward_meas (t : ℝ) : Measurable (forward (n := n) t) :=
  Measurable.of_eval fun _ => Doob.pos_meas _

theorem backward_meas (t : ℝ) : Measurable (backward (n := n) t) :=
  Measurable.of_eval fun _ => Doob.pos_meas _

theorem reversal (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (ht : 0 < t) :
    (tilt b t z R).map (forward t) = (tilt b t z R).map (backward t) := by
  obtain ⟨c,C,_,_,hC,h⟩ := tilt_bounds hn hb p hz ht
  have : IsFiniteMeasure (tilt b t z R) :=
    ⟨lt_of_le_of_lt (h univ MeasurableSet.univ).2
      (ENNReal.mul_lt_top hC.lt_top (measure_lt_top _ _))⟩
  refine ext_of_generate_finite _ (generate (Row n))
    (isPiSystem_piiUnionInter _ (slice_pi (Row n)) _) ?_ ?_
  · intro E he
    have H : MeasurableSet E := (generate (Row n)).ge _
      (MeasurableSpace.measurableSet_generateFrom he)
    rw [Measure.map_apply (forward_meas t) H,Measure.map_apply (backward_meas t) H]
    obtain ⟨S,_,F,hf,rfl⟩ := he
    obtain ⟨f,K⟩ := cylinder hn hb p hz ht hf
    obtain ⟨g,G⟩ := K.move hn hb p
      (add_nonneg ht.le (le_min ht.le (S.sup id).val_nonneg)) (v := t) ht.le
      (t := t+t) (add_le_add_right (min_le_left _ _) _) (by ring)
    exact finish hn hb p hz ht G
  rw [Measure.map_apply (forward_meas t) MeasurableSet.univ,
    Measure.map_apply (backward_meas t) MeasurableSet.univ,preimage_univ,preimage_univ]


theorem compare (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (ht : 0 < t) :
    ∃ K : ℝ, 0 < K ∧ ∀ E : Set (ℝ≥0 → Row n), MeasurableSet E →
      R.real (backward t ⁻¹' E) ≤ K * R.real (forward t ⁻¹' E) := by
  obtain ⟨c,C,hc,hc',hC,h⟩ := tilt_bounds hn hb p hz ht
  have hc0 := ENNReal.toReal_pos hc.ne' hc'
  have hC0 := ENNReal.toReal_nonneg (a := C)
  refine ⟨(C.toReal+1)/c.toReal,by positivity,?_⟩
  intro E he
  have H := congrArg (fun μ : Measure (ℝ≥0 → Row n) => μ E) (reversal hn hb p hz ht)
  change (tilt b t z R).map (forward t) E = (tilt b t z R).map (backward t) E at H
  rw [Measure.map_apply (forward_meas t) he,Measure.map_apply (backward_meas t) he] at H
  have G := (h _ (backward_meas t he)).1.trans (H.symm.trans_le (h _ (forward_meas t he)).2)
  have L := ENNReal.toReal_mono (ENNReal.mul_ne_top hC (measure_ne_top _ _)) G
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul] at L
  rw [div_mul_eq_mul_div,le_div_iff₀ hc0,mul_comm _ c.toReal]
  exact L.trans (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg)

end FlagAreas.Return
