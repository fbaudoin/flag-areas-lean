module

public import FlagAreas.Doob.Dual

/-! Matching forward and joined paths at finitely many observation times. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Doob

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}

variable [IsProbabilityMeasure R] {A B : Set (Pinned.Path n)}

open Uniqueness (slice slice_pi generate)

variable {S : Finset ℝ≥0} {F : ℝ≥0 → Set (ℝ≥0 → Row n)}

def cut (t s : ℝ) (u : ℝ≥0) := max t (min s (u : ℝ))

theorem cut_le (hst : t ≤ s) (u : ℝ≥0) : cut t s u ≤ s :=
  max_le hst (min_le_left _ _)

theorem cylinder (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (ht : 0 < t) (hst' : t < s) (hs : s < t+t)
    (hf : ∀ i ∈ S, F i ∈ slice (Row n) i) :
    let a := cut t s (S.sup id)
    let E := ⋂ i ∈ S, F i
    ∃ C B f, Past t C ∧ observed t s ⁻¹' E = univ ×ˢ (C ×ˢ B) ∧
      Dual R a (t+t-a) (history s ⁻¹' E) B
        (fun γ => part b t z R C (position t γ)) f := by
  have hst := hst'.le
  induction S using Finset.induction_on_max with
  | empty =>
    have H : Past t (univ : Set (Pinned.Path n)) := ⟨_,MeasurableSet.univ,preimage_univ⟩
    have e : cut t s ⊥ = t := max_eq_left ((min_le_right _ _).trans ht.le)
    simp only [Finset.sup_empty,Finset.notMem_empty,iInter_of_empty,iInter_univ,preimage_univ,
      e,add_sub_cancel_right]
    exact ⟨univ,univ,_,H,by simp,start hn hb ht hz p H⟩
  | insert i S hlt ih =>
    have hf' : ∀ j ∈ S, F j ∈ slice (Row n) j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hle : S.sup id ≤ i := Finset.sup_le fun j hj => (hlt j hj).le
    obtain ⟨D,hD,eq⟩ := hf i (Finset.mem_insert_self _ _)
    simp only [Finset.sup_insert,id_eq,sup_eq_left.mpr hle,Finset.set_biInter_insert,
      ← eq,preimage_inter]
    by_cases hi : (i : ℝ) ≤ t
    · let E := (fun x : ℝ≥0 → Row n => x i) ⁻¹' D ∩ ⋂ j ∈ S, F j
      have hm : MeasurableSet E := by
        refine ((measurable_pi_apply i) hD).inter (MeasurableSet.biInter S.countable_toSet ?_)
        intro j hj
        obtain ⟨G,hG,eG⟩ := hf' j hj
        rw [← eG]
        exact measurable_pi_apply _ hG
      have he (γ : Pinned.Path n) : history s γ ∈ E ↔ history t γ ∈ E := by
        have h (j : ℝ≥0) (hj : j ≤ i) : history s γ j = history t γ j := by
          have hu := (show (j : ℝ) ≤ i from hj).trans hi
          simp [history,min_eq_right hu,min_eq_right (hu.trans hst)]
        simp only [E,mem_inter_iff,mem_preimage,mem_iInter,h i le_rfl]
        refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
        obtain ⟨G,_,eG⟩ := hf' j hj
        rw [← eG]
        simp only [mem_preimage,h j (hlt j hj).le]
      have hp : Past t (history s ⁻¹' E) := ⟨E,hm,Set.ext fun γ => (he γ).symm⟩
      have e : cut t s i = t := max_eq_left ((min_le_right _ _).trans hi)
      rw [e,add_sub_cancel_right]
      refine ⟨_,univ,_,hp,?_,start hn hb ht hz p hp⟩
      ext w
      have h (j : ℝ≥0) (hj : j ≤ i) : observed t s w j = history s w.2.1 j := by
        rw [observed,loop,ite_eq_left ((min_le_right _ _).trans
          ((show (j : ℝ) ≤ i from hj).trans hi))]
        rfl
      simp only [E,mem_inter_iff,mem_preimage,mem_iInter,mem_prod,mem_univ,true_and,and_true,h i le_rfl]
      refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
      obtain ⟨G,_,eG⟩ := hf' j hj
      rw [← eG]
      simp only [mem_preimage,h j (hlt j hj).le]
    obtain ⟨C,B,f,hC,hB,H⟩ := ih hf'
    have hti : t < min s (i : ℝ) := lt_min hst' (lt_of_not_ge hi)
    have hu : cut t s (S.sup id) ≤ cut t s i :=
      max_le_max le_rfl (min_le_min le_rfl (show (S.sup id : ℝ≥0) ≤ i from hle))
    have ha := ht.le.trans (le_max_left t (min s ((S.sup id : ℝ≥0) : ℝ)))
    have hv := sub_nonneg.mpr ((cut_le hst i).trans hs.le)
    obtain ⟨g,G⟩ := H.move hn hb p ha hv hu (by ring)
    rw [show cut t s i = min s (i : ℝ) from max_eq_right hti.le] at G hv ⊢
    refine ⟨C,_,_,hC,?_,G.observe (ht.le.trans hti.le) hv hD⟩
    rw [hB]
    ext w
    simp [observed,loop,not_le.mpr hti,position,and_assoc,and_comm]


theorem late_cylinder [IsFiniteMeasure μ] (ref : Reference μ)
    (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (ht : 0 < t) (hst : t/2 < s) (hs : s < t)
    (hf : ∀ i ∈ S, F i ∈ slice (Row n) i) :
    let E := ⋂ i ∈ S, F i
    bridge μ b t z R (observed (t/2) s ⁻¹' E) =
      (density b t z z)⁻¹ * ∫⁻ γ in history s ⁻¹' E, density b (t-s) (position s γ) z ∂R := by
  have hh := half_pos ht
  obtain ⟨C,B,f,hC,he,H⟩ := cylinder hn hb p hz hh hst (by rwa [add_halves]) hf
  have ha := hh.le.trans (le_max_left (t/2) (min s ((S.sup id : ℝ≥0) : ℝ)))
  obtain ⟨g,G⟩ := H.move hn hb p ha (sub_pos.mpr hs).le (cut_le hst.le _) (by
    rw [add_halves];ring)
  have hd : Pinned.mass b (t/2) (masses z) = density b t z z := by
    rw [Pinned.mass,add_halves,density,Surface.kernel,step_self (nonzero hz)]
  dsimp only
  rw [he,bridge,pair_events ref hn hb hh hz p hC.meas H.event,hd,
    G.finish hn hb p hz (sub_pos.mpr hs)]

theorem observed_meas (t s : ℝ) : Measurable (observed (n := n) t s) := by
  refine Measurable.of_eval fun u => ?_
  unfold observed loop
  split
  · exact (pos_meas _).comp (measurable_fst.comp measurable_snd)
  · exact (pos_meas _).comp (measurable_snd.comp measurable_snd)

end FlagAreas.Doob
