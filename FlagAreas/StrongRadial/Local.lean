module

public import FlagAreas.StrongRadial.Contract

/-! Localization of stochastic sums at each observation time. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongRadial

open FlagAreas.Strong (Bound)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ 𝒢 : Filtration ℝ≥0 m} {X Y : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t T d R δ : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P] {c : Rates n}


variable {S : ℝ → Set Ω} {Y' : ℝ → Ω → Coord n} {B' : Noise n Ω}

structure Guard (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (X : ℝ → Ω → Coord n)
    (δ : ℝ) (S : ℝ → Set Ω) : Prop where
  meas : ∀ t, 0 ≤ t → MeasurableSet[ℱ t.toNNReal] (S t)
  valid : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ω ∈ S t → ∀ s ∈ Icc 0 t, ω ∈ S s ∧ cut δ (X s ω) = X s ω

omit [IsProbabilityMeasure P] in
theorem Solution.guard (p : Solution P ℱ X B c) (δ : ℝ) : Guard P ℱ X δ (safe X δ) := by
  refine ⟨fun _ ht => p.safe_meas δ ht,?_⟩
  filter_upwards [p.paths] with ω hw t ht h s hs
  have H := (safe_iff hw.1 ht).mp h
  exact ⟨(safe_iff hw.1 hs.1).mpr fun a ha => H a ⟨ha.1,ha.2.trans hs.2⟩,
    cut_eq (fun i => (p.box s hs.1 ω i).2) (H s hs)⟩

omit [IsProbabilityMeasure P] in
theorem Guard.inter {D : ℝ → Set Ω} (p : Guard P ℱ X δ S) (q : Guard P ℱ Y δ D) :
    Guard P ℱ X δ (fun t => S t ∩ D t) := by
  refine ⟨fun t ht => (p.meas t ht).inter (q.meas t ht),?_⟩
  filter_upwards [p.valid,q.valid] with ω hw hg t ht h s hs
  exact ⟨⟨(hw t ht h.1 s hs).1,(hg t ht h.2 s hs).1⟩,(hw t ht h.1 s hs).2⟩

def replaceOn (S : ℝ → Set Ω) (X Y : ℝ → Ω → Coord n) (s : ℝ) (ω : Ω) : Coord n :=
  open Classical in if ω ∈ S s then X s ω else Y s ω

def Error (P : Measure Ω) (X Y : ℝ → Ω → Coord n) (S : ℝ → Set Ω) (T d R : ℝ) :=
  ∀ k t, t ∈ Icc 0 T →
    Bound P ((S t).indicator (fun ω => X t ω k - Y t ω k)) (R * Real.exp (d*t))

omit [IsProbabilityMeasure P] in
theorem Guard.seen (g : Guard P ℱ X δ S) (mx : Seen ℱ X T) (my : Seen ℱ Y T) :
    Seen ℱ (replaceOn S X Y) T := by
  classical
  intro t ht
  exact Measurable.piecewise (g.meas t ht.1) (mx t ht) (my t ht)

omit [IsProbabilityMeasure P] in
theorem Error.estimate (h : Error P X Y S T d R) : Estimate P (replaceOn S X Y) Y T d R := by
  intro k t ht
  have e : (fun ω => replaceOn S X Y t ω k - Y t ω k) =
      (S t).indicator (fun ω => X t ω k - Y t ω k) := by
    funext ω
    by_cases hw : ω ∈ S t <;> simp [replaceOn,hw]
  rw [e]
  exact h k t ht

omit [IsProbabilityMeasure P] in
theorem Guard.agree (g : Guard P ℱ X δ S) (Y : ℝ → Ω → Coord n) (B : Noise n Ω)
    (ht : 0 ≤ t) (k : Fin n) (M : Mesh t) (N : ℕ) :
    (S t).indicator (step δ (replaceOn S X Y) B k M N) =ᵐ[P]
      (S t).indicator (update X B k M N) := by
  filter_upwards [g.valid] with ω hw
  by_cases h : ω ∈ S t
  · rw [indicator_of_mem h,indicator_of_mem h]
    unfold step update
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l hl => ?_
      obtain ⟨hm,he⟩ := hw t ht h _ (M.mem ht (Finset.mem_range.mp hl).le)
      simp only [coeff,replaceOn,ite_eq_left hm,he]
    · refine Finset.sum_congr rfl fun l hl => ?_
      obtain ⟨hm,_⟩ := hw t ht h _ (M.mem ht (Finset.mem_range.mp hl).le)
      simp only [replaceOn,ite_eq_left hm]
  rw [indicator_of_notMem h,indicator_of_notMem h]

omit [IsProbabilityMeasure P] in
theorem Solution.seenOn (p : Solution P ℱ X B c) (T : ℝ) : Seen ℱ X T :=
  fun t ht => p.seen t ht.1

def Upper (𝒢 : Filtration ℝ≥0 m) (B : Noise n Ω) :=
  ∀ i j, i < j → ∀ t, 0 ≤ t → Measurable[𝒢 t.toNNReal] (B i j t)

theorem step_meas (h : Seen 𝒢 Y T) (hb : Upper 𝒢 B) (δ : ℝ)
    (ht : t ∈ Icc 0 T) (k : Fin n) (M : Mesh t) (N : ℕ) :
    Measurable[𝒢 t.toNNReal] (step δ Y B k M N) := by
  have K (s : ℝ) (hs : s ∈ Icc 0 t) : Measurable[𝒢 t.toNNReal] (Y s) :=
    (h s ⟨hs.1,hs.2.trans ht.2⟩).mono (𝒢.mono (Real.toNNReal_mono hs.2)) le_rfl
  have G i j (hij : i < j) (s : ℝ) (hs : s ∈ Icc 0 t) : Measurable[𝒢 t.toNNReal] (B i j s) :=
    (hb i j hij s hs.1).mono (𝒢.mono (Real.toNNReal_mono hs.2)) le_rfl
  let _ := 𝒢 t.toNNReal
  unfold step Strong.sum left
  apply Measurable.add
  · apply Finset.measurable_fun_sum
    intro i _
    apply Finset.measurable_fun_sum
    intro j _
    apply Finset.measurable_fun_sum
    intro l hl
    have e := Finset.mem_range.mp hl
    by_cases hij : i < j
    · exact ((coeff_cont δ k i j).measurable.comp (K _ (M.mem ht.1 e.le))).mul
        ((G i j hij _ (M.mem ht.1 e)).sub (G i j hij _ (M.mem ht.1 e.le)))
    simp only [coeff,sigma,ite_eq_right hij,zero_mul]
    exact measurable_const
  · apply Finset.measurable_fun_sum
    intro l hl
    exact ((drift_cont k).measurable.comp (K _ (M.mem ht.1 (Finset.mem_range.mp hl).le))).mul_const _

omit [IsProbabilityMeasure P] in
theorem Guard.limit (g : Guard P ℱ X δ S) (p : Solution P ℱ X B c) (Y : ℝ → Ω → Coord n)
    (ht : 0 ≤ t) (k : Fin n) (M : Mesh t) :
    TendstoInMeasure P (fun N => (S t).indicator (step δ (replaceOn S X Y) B k M N)) atTop
      ((S t).indicator (fun ω => X t ω k - X 0 ω k)) :=
  ((p.equation k t ht M).indicator (S t)).congr_left fun N => (g.agree Y B ht k M N).symm
end FlagAreas.StrongRadial
