module

public import FlagAreas.Endpoint.Moments

/-! Construct a probability from complex weights with positive simplex moments. -/

open Filter Topology MeasureTheory Set Complex

@[expose] public noncomputable section

namespace FlagAreas.Endpoint

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Coord n} {Z : Ω → ℂ}

theorem weighted_event (hm : Measurable X) {s : Set (Coord n)} (hs : MeasurableSet s) :
    weighted P X Z (ind s) = ∫ ω in X ⁻¹' s, Z ω ∂P := by
  rw [weighted,← integral_indicator (hm hs)]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases h : X ω ∈ s <;> simp [ind,indicator,h]

theorem probability_of_moments (hm : Measurable X) (hx : ∀ᵐ ω ∂P, Simplex (X ω))
    (hz : Integrable Z P) (pos : ∀ k, Positive (weighted P X Z (power k)))
    (mass : weighted P X Z (power 0) = 1) :
    ∃ Q : ProbabilityMeasure (Coord n), (Q : Measure (Coord n)) ≪ P.map X ∧
      ∀ s : Set (Coord n), MeasurableSet s →
        (∫ ω in X ⁻¹' s, Z ω ∂P) = ↑((Q : Measure (Coord n)).real s) := by
  let L (s : Set (Coord n)) := ∫ ω in X ⁻¹' s, Z ω ∂P
  have hp (s : Set (Coord n)) (hs : MeasurableSet s) : Positive (L s) := by
    have H := (weighted_functional hm hx hz).positive_event pos hs
    rwa [weighted_event hm hs] at H
  have hu : L univ = 1 := by
    simpa [weighted,power,L] using mass
  let Q : Measure (Coord n) := Measure.ofMeasurable (fun s _ => ENNReal.ofReal (L s).re)
    (by simp [L]) (by
      intro f hf hd
      have hh : HasSum (fun i => L (f i)) (L (⋃ i, f i)) := by
        unfold L
        rw [preimage_iUnion]
        exact hasSum_integral_iUnion (fun i => hm (hf i))
          (fun i j hij => (hd hij).preimage X) hz.integrableOn
      rw [← (hasSum_re hh).tsum_eq,ENNReal.ofReal_tsum_of_nonneg
        (fun i => (hp _ (hf i)).1) (hasSum_re hh).summable])
  have he (s : Set (Coord n)) (hs : MeasurableSet s) : Q s = ENNReal.ofReal (L s).re :=
    Measure.ofMeasurable_apply s hs
  have hQ : IsProbabilityMeasure Q := ⟨by rw [he _ MeasurableSet.univ,hu]; simp⟩
  refine ⟨⟨Q,hQ⟩, ?_, ?_⟩
  · apply Measure.AbsolutelyContinuous.mk
    intro s hs h
    rw [Measure.map_apply hm hs] at h
    change Q s = 0
    rw [he s hs]
    simp [L,h]
  · intro s hs
    change L s = ↑(Q.real s)
    rw [measureReal_def,he _ hs,ENNReal.toReal_ofReal (hp _ hs).1]
    exact Complex.ext rfl (hp _ hs).2


variable [IsProbabilityMeasure P]
    {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n} {x : Coord n} {a : State n}
    {b t : ℝ} {u : Coord n}

def tilt (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) (u x : Coord n)
    (a : State n) (b t : ℝ) (ω : Ω) : ℂ := mode u (Y t ω) (A t ω) * factor u x a b t

omit [IsProbabilityMeasure P] in
theorem weighted_power (p : InteriorPaths P Y A) (ht : 0 ≤ t) (k : Index n) :
    weighted P (Y t) (tilt Y A u x a b t) (power k) =
      moment P Y A u k t * factor u x a b t := by
  rw [weighted,moment,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [p.paths] with ω h
  rw [mixed_eq u k _ (fun j => (h.2.2 t ht j).1),tilt]
  ring

theorem tilt_integrable (p : InteriorPaths P Y A) (ht : 0 ≤ t) :
    Integrable (tilt Y A u x a b t) P := by
  apply ((integrable_mixed u 0 p t ht).mul_const (factor u x a b t)).congr
  filter_upwards [p.paths] with ω h
  rw [mixed_eq u 0 _ (fun j => (h.2.2 t ht j).1)]
  simp [tilt,power]

/-- Every solution yields a probability for the shifted radial endpoint.
Its event probabilities are the normalized, complex-weighted expectations. -/
theorem tilted_probability (p : InteriorPaths P Y A) (ht : 0 ≤ t)
    (sum : ∀ᵐ ω ∂P, ∑ j, Y t ω j = 1)
    (H : System u b (moment P Y A u)) (hx : ∀ j, 0 < x j)
    (init : ∀ᵐ ω ∂P, Y 0 ω = x ∧ A 0 ω = a) :
    ∃ Q : ProbabilityMeasure (Coord n), (Q : Measure (Coord n)) ≪ P.map (Y t) ∧
      ∀ s : Set (Coord n), MeasurableSet s →
        (∫ ω in Y t ⁻¹' s, tilt Y A u x a b t ω ∂P) = ↑((Q : Measure (Coord n)).real s) := by
  apply probability_of_moments (Measurable.of_eval (p.radial t)) _ (tilt_integrable p ht)
  · intro k
    rw [weighted_power p ht]
    exact (normalized H hx init).positive hx k t ht
  · rw [weighted_power p ht]
    exact (normalized H hx init).mass t ht
  · filter_upwards [p.paths,sum] with ω h hs
    exact ⟨fun j => ⟨(h.2.2 t ht j).1.le,(h.2.2 t ht j).2⟩,hs⟩

end FlagAreas.Endpoint
