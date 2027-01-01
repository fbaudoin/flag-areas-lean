module

public import FlagAreas.Doob.Main

/-! Uniqueness of the closed-interval law of a bridge. -/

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

open Uniqueness (slice slice_pi generate)
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {X : ℝ → Ω → Row n} {Y : ℝ → Γ → Row n}

def segment (X : ℝ → Ω → Row n) (t : ℝ) (ω : Ω) (i : ℝ≥0) := X (min t i) ω

def pad (t : ℝ) (z : Row n) (x : ℝ≥0 → Row n) (i : ℝ≥0) :=
  if (i : ℝ) < t then x i else z

theorem pad_meas (t : ℝ) (z : Row n) : Measurable (pad t z) := by
  refine Measurable.of_eval fun i => ?_
  unfold pad
  split
  · exact measurable_pi_apply _
  · exact measurable_const

theorem before (ht : 0 < t) (S : Finset ℝ≥0) :
    ∃ s : ℝ, 0 ≤ s ∧ s < t ∧ ∀ i ∈ S, (i : ℝ) < t → (i : ℝ) ≤ s := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,ht,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨s,hs,hst,H⟩ := ih
    by_cases h : (i : ℝ) < t
    · refine ⟨max s i,hs.trans (le_max_left _ _),max_lt hst h,?_⟩
      intro j hj hjt
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact le_max_right _ _
      exact (H j hj hjt).trans (le_max_left _ _)
    refine ⟨s,hs,hst,?_⟩
    intro j hj hjt
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (h hjt).elim
    exact H j hj hjt

theorem pad_event {S : Finset ℝ≥0} {F : ℝ≥0 → Set (ℝ≥0 → Row n)}
    (hf : ∀ i ∈ S, F i ∈ slice (Row n) i)
    (hs : ∀ i ∈ S, (i : ℝ) < t → (i : ℝ) ≤ s) (h : ∀ᵐ ω ∂P, X t ω = z) :
    segment X t ⁻¹' (⋂ i ∈ S, F i) =ᵐ[P]
      segment X s ⁻¹' (pad t z ⁻¹' (⋂ i ∈ S, F i)) := by
  filter_upwards [h] with ω hw
  simp only [mem_preimage,mem_iInter]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  obtain ⟨G,_,eG⟩ := hf i hi
  rw [← eG]
  by_cases hit : (i : ℝ) < t
  · simp [pad,hit,segment,min_eq_right hit.le,min_eq_right (hs i hi hit)]
  simp [pad,hit,segment,min_eq_left (le_of_not_gt hit),hw]


theorem unique [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ht : 0 < t) (hx : ∀ᵐ ω ∂P, X t ω = z) (hy : ∀ᵐ ω ∂Q, Y t ω = z)
    (mx : ∀ s, 0 ≤ s → s ≤ t → Measurable (segment X s))
    (my : ∀ s, 0 ≤ s → s ≤ t → Measurable (segment Y s))
    (he : ∀ s, 0 ≤ s → s < t → P.map (segment X s) = Q.map (segment Y s)) :
    P.map (segment X t) = Q.map (segment Y t) := by
  refine ext_of_generate_finite _ (generate (Row n))
    (isPiSystem_piiUnionInter _ (slice_pi (Row n)) _) ?_ ?_
  · intro E hE
    have H : MeasurableSet E := (generate (Row n)).ge _
      (MeasurableSpace.measurableSet_generateFrom hE)
    rw [Measure.map_apply (mx _ ht.le le_rfl) H,Measure.map_apply (my _ ht.le le_rfl) H]
    obtain ⟨S,_,F,hf,rfl⟩ := hE
    obtain ⟨s,hs,hst,h⟩ := before ht S
    have hm := pad_meas t z H
    rw [measure_congr (pad_event hf h hx),measure_congr (pad_event hf h hy),
      ← Measure.map_apply (mx _ hs hst.le) hm,← Measure.map_apply (my _ hs hst.le) hm,he s hs hst]
  rw [Measure.map_apply (mx _ ht.le le_rfl) MeasurableSet.univ,
    Measure.map_apply (my _ ht.le le_rfl) MeasurableSet.univ,
    preimage_univ,preimage_univ,measure_univ,measure_univ]

def readWind (t : ℝ) : (ℝ≥0 → Row n) → State n :=
  wind (fun s x => x s.toNNReal) t

theorem read_meas (t : ℝ) : Measurable (readWind (n := n) t) :=
  wind_measurable t fun s _ i => (measurable_pi_apply i).comp (measurable_pi_apply s.toNNReal)

omit [MeasurableSpace Ω] in
theorem read_eq (ht : 0 ≤ t) (X : ℝ → Ω → Row n) :
    readWind t ∘ segment X t = wind X t := by
  funext ω
  ext i
  simp only [Function.comp_apply,readWind,wind,WithLp.ofLp_toLp,max_eq_left ht,increment]
  congr 1
  funext N
  refine Finset.sum_congr rfl fun k hk => ?_
  have h := Finset.mem_range.mp hk
  have H := grid_mem ht (Nat.succ_le_of_lt h)
  have G := grid_mem ht h.le
  simp only [segment,Real.coe_toNNReal _ H.1,Real.coe_toNNReal _ G.1,
    min_eq_right H.2,min_eq_right G.2]


/-- The winding probabilities hold on any probability space realizing
the bridge histories and the deterministic endpoint. -/
theorem winding [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hz : z ∈ regularSphere n) (p : Source b z R)
    (hx : ∀ᵐ ω ∂P, X t ω = z)
    (mx : ∀ s, 0 ≤ s → s ≤ t → Measurable (X s))
    (he : ∀ s, 0 ≤ s → s < t →
      P.map (segment X s) = (weighted b t s z R).map (history s))
    (k : WindingIndex n) :
    P.real {ω | wind X t ω = radians (Period.grid k)} = loopWeight b t (masses z) k := by
  obtain ⟨μ,_,ref⟩ := reference_exists (show 0 < n by omega)
  have H := p.loop_law ref hn hb hz.2 (nonzero hz) ht
  have := H.probability
  have hX (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : Measurable (segment X s) :=
    Measurable.of_eval fun i => mx _ (le_min hs i.val_nonneg) ((min_le_left _ _).trans hst)
  have hy : ∀ᵐ w ∂bridge μ b t z R, loop (t/2) t w = z := H.paths.mono fun _ hw => hw.2.1
  have h := unique ht hx hy hX (fun s _ _ => observed_meas (t/2) s)
    (fun s hs hst => (he s hs hst).trans (bridge_law ref hn hb p hz hs hst).symm)
  let E := readWind (n := n) t ⁻¹' {radians (Period.grid k)}
  have hm : MeasurableSet E := read_meas t (measurableSet_singleton _)
  have G := congrArg (fun ν : Measure (ℝ≥0 → Row n) => ν E) h
  rw [Measure.map_apply (hX _ ht.le le_rfl) hm,Measure.map_apply (show Measurable (segment (loop (n := n) (t/2)) t) from observed_meas _ _) hm] at G
  unfold E at G
  rw [← preimage_comp,← preimage_comp,read_eq ht.le,read_eq ht.le] at G
  exact (congrArg ENNReal.toReal G).trans (H.formula k)

end FlagAreas.Doob
