module

public import FlagAreas.Strong.Flow

/-! Stationary independent multiplicative increments, jointly with the driving noise. -/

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

open scoped FlagAreas.Normal

variable {Z : Ω → Frame n} {D : Directions n}

def relative (U : ℝ → Ω → Frame n) (s : ℝ≥0) (t : ℝ) (x : Ω) :=
  (U s x)⁻¹ * U (s+t) x

theorem relative_solution [NeZero n] (p : Solution P ℱ U B c a)
    (hD : ∀ i j, Skew (D i j)) (hd : Diagonal D c) (ha : Correction D a) (s : ℝ≥0) :
    Solution P (Normal.later ℱ s) (relative U s) (future s B) c a := by
  have hp := (converse hD hd ha p.continuous p.drivers p.equation).1
  have r := restart p hp hD ha s
  have hz : Measurable[Normal.later ℱ s 0] (U s) := by
    have H := start_meas r.continuous
    simpa only [TwoPoint.tailPath,add_zero] using H
  have q := move_cont r.continuous hz.inv
  have e := move_ito r hz.inv
  exact ⟨q,r.drivers,(converse hD hd ha q r.drivers e).2,e⟩

abbrev Trajectory (n : ℕ) := (ℝ≥0 → Frame n) × Tail n

def joint (U : ℝ → Ω → Frame n) (B : Noise n Ω) (x : Ω) : Trajectory n :=
  (fun t => U t x,record B x)

def from_noise (f : ℝ → Input n → Frame n) (z : Tail n) : Trajectory n :=
  (fun t => run f t (1,z),z)

theorem from_noise_meas {f : ℝ → Input n → Frame n} (hf : ∀ t, Measurable (f t)) :
    Measurable (from_noise f) :=
  (Measurable.of_eval fun t : ℝ≥0 =>
    (run_meas hf t).comp (measurable_const.prodMk measurable_id)).prodMk measurable_id

omit [IsProbabilityMeasure P] in
theorem read_noise (p : Solution P ℱ U B c a) (h0 : U 0 =ᵐ[P] fun _ => 1)
    {f : ℝ → Input n → Frame n} (e : Reads P U B f) :
    joint U B =ᵐ[P] from_noise f ∘ record B := by
  filter_upwards [e.eq p.continuous,h0] with x hx he
  refine Prod.ext (funext fun s => ?_) rfl
  change U s x = run f s (1,record B x)
  rw [hx s s.coe_nonneg]
  simp only [motion,input,he]
  rfl

theorem increments [NeZero n] (p : Solution P ℱ U B c a)
    (hD : ∀ i j, Skew (D i j)) (hd : Diagonal D c) (ha : Correction D a)
    (s : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (P.restrict A).map (joint (relative U s) (future s B)) =
      P A • P.map (joint (relative U 0) (future 0 B)) := by
  have q := relative_solution p hD hd ha 0
  have r := relative_solution p hD hd ha s
  have z (u : ℝ≥0) : relative U u 0 = fun _ => 1 := by funext x; simp [relative]
  obtain ⟨f,hf,e⟩ := solution_map q.continuous q.drivers q.equation
  have w : Measurable[Normal.later ℱ s 0] (relative U s 0) := start_meas r.continuous
  have h := matching q.continuous q.drivers w r.drivers
    (by rw [z s,z 0])
  obtain ⟨v,hv⟩ := realize q hf e w r.drivers h
  have he := pathwise r.continuous v.continuous r.drivers r.equation v.equation hv.symm
  have K : joint (relative U s) (future s B) =ᵐ[P] from_noise f ∘ record (future s B) := by
    filter_upwards [he] with x hx
    refine Prod.ext (funext fun u => ?_) rfl
    change relative U s u x = run f u (1,record (future s B) x)
    rw [hx u u.coe_nonneg]
    unfold motion input
    rw [z s]
    rfl
  have H := read_noise q (EventuallyEq.of_eq (z 0)) e
  have hs : MeasurableSet[Normal.later ℱ s 0] A := by
    change MeasurableSet[ℱ (s+0)] A
    rwa [add_zero]
  have mu (u : ℝ≥0) : Measurable (record (future u B)) :=
    Measurable.of_eval fun t => read (later p.drivers u) t.coe_nonneg
  have eq : P.map (record (future s B)) = P.map (record (future 0 B)) := by
    have hu (u : ℝ≥0) : MeasurableSet[Normal.later ℱ u 0] univ := by
      let _ := Normal.later ℱ u 0
      exact .univ
    simpa using past_law r.drivers q.drivers (hu s) (hu 0) (by simp)
  rw [Measure.map_congr (ae_restrict_of_ae K),Measure.map_congr H,
    ← Measure.map_map (from_noise_meas hf) (mu s),← Measure.map_map (from_noise_meas hf) (mu 0),
    restricted r.drivers hs,eq,Measure.map_smul]
  exact (from_noise_meas hf).aemeasurable

end FlagAreas.Strong
