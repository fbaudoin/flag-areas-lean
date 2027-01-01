module

public import FlagAreas.Gaussian.PastWeight

/-! The Fourier moment equations after a deterministic observation time. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching FlagAreas.Geometry FlagAreas.Endpoint
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {Z W : ℝ → Ω → ℂ} {f g : Ω → ℂ} {u : Coord n} {b : ℝ} {k : Index n}
    {E : Set Ω} {S T : ℝ≥0}

def later (ℱ : Filtration ℝ≥0 m) (S : ℝ≥0) : Filtration ℝ≥0 m where
  seq t := ℱ (max S t)
  mono' := fun _ _ h => ℱ.mono (max_le_max le_rfl h)
  le' _ := ℱ.le _

def scale (f : Ω → ℂ) (Z : ℝ → Ω → ℂ) (t : ℝ) (ω : Ω) := f ω * Z t ω

structure After (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (S : ℝ≥0)
    (Y : ℝ → Ω → Coord n) (Z : ℝ → Ω → ℂ) (u : Coord n) (b : ℝ)
    : Prop extends Paths P ℱ Y Z where
  deriv : ∀ {s t : ℝ} {E : Set Ω}, S ≤ s → MeasurableSet[ℱ s.toNNReal] E → s < t →
    ∀ k, HasDerivAt (momentOn P Y Z u E k) (rhs u b (momentOn P Y Z u E) k t) t

variable [IsProbabilityMeasure P]

theorem Tests.after (q : Tests P ℱ Y Z u b) (hf : Measurable[ℱ S] f)
    (hb : ∀ᵐ ω ∂P, ‖f ω‖ ≤ 1) :
    After P (later ℱ S) S Y (scale f Z) u b := by
  constructor
  · refine ⟨fun t ht => (q.radial t ht).mono (ℱ.mono (le_max_right _ _)) le_rfl,?_,?_⟩
    · intro t ht
      exact (hf.mono (ℱ.mono (le_max_left S t.toNNReal)) le_rfl).mul
        ((q.obs t ht).mono (ℱ.mono (le_max_right _ _)) le_rfl)
    filter_upwards [q.paths,hb] with ω h hw
    exact ⟨h.1,continuousOn_const.mul h.2.1,fun t ht => ⟨by
      rw [scale,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (h.2.2 t ht).1,(h.2.2 t ht).2⟩⟩
  intro s t E hs he ht k
  have hs' := S.val_nonneg.trans hs
  have hl : S ≤ s.toNNReal := by
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hs']
    exact hs
  change MeasurableSet[ℱ (max S s.toNNReal)] E at he
  rw [max_eq_right hl] at he
  have hm := hf.mono (ℱ.mono hl) le_rfl
  have hd := past_deriv (q.test k) (q.bounded u b k) ((q.cont u).mono fun _ h => h k)
    hs' he ht hm hb
  have hI (l : Index n) := (past_integrable hm hb (q.integrable u l (hs'.trans ht.le))).restrict (s := E)
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :=
    (hI (lower k i)).mul_const (↑(gain u k i):ℂ)
  unfold action rhs at hd
  simp only [mul_sub,Finset.mul_sum,← mul_assoc] at hd
  rw [integral_sub (integrable_finsetSum _ hi) ((hI k).mul_const _),
    integral_finsetSum _ hi] at hd
  simp only [integral_mul_const] at hd
  unfold rhs momentOn
  simpa only [basis,scale,mul_assoc] using! hd

end FlagAreas.Gaussian
