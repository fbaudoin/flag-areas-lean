module

public import FlagAreas.StrongRadial.Local

/-! Contraction after restriction to the event of no exit. -/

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

def Agree {P : Measure Ω} (B B' : Noise n Ω) := ∀ i j, i < j → ∀ t, 0 ≤ t → B i j t =ᵐ[P] B' i j t

omit [IsProbabilityMeasure P] in
theorem agree_step (he : Agree (P := P) B B') (ht : 0 ≤ t) (X : ℝ → Ω → Coord n)
    (δ : ℝ) (k : Fin n) (M : Mesh t) (N : ℕ) :
    step δ X B k M N =ᵐ[P] step δ X B' k M N := by
  have H (i j : Fin n) (l : ℕ) : ∀ᵐ ω ∂P, i < j →
      B i j (M.time N l) ω = B' i j (M.time N l) ω := by
    by_cases h : i < j
    · exact (he i j h _ (M.nonneg ht N l)).mono fun _ hw _ => hw
    exact .of_forall fun _ h' => (h h').elim
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (H i j)] with ω hw
  unfold step
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  by_cases h : i < j
  · rw [hw i j _ h,hw i j _ h]
  simp [coeff,sigma,h]

omit [IsProbabilityMeasure P] in
theorem restrict_bound {F : Ω → ℝ} (h : Bound P F R) {E : Set Ω} (he : MeasurableSet E) :
    Bound P (E.indicator F) R := by
  have H := h.mem.indicator he.nullMeasurableSet
  refine ⟨H,(integral_mono H.integrable_sq h.mem.integrable_sq ?_).trans h.le⟩
  intro ω
  by_cases hw : ω ∈ E
  · simp [hw]
  simp [hw,sq_nonneg]

theorem local_step (p : Solution P ℱ X B c) (g : Guard P ℱ X δ S)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (hR : 0 ≤ R) (hd : 0 < d) (hd' : 4 * budget c δ T ≤ d)
    (my : Seen ℱ Y T) (h : Error P X Y S T d R) (k : Fin n) (ht : t ∈ Icc 0 T)
    (M : Mesh t) (N : ℕ) :
    Bound P ((S t).indicator (fun ω => step δ (replaceOn S X Y) B k M N ω - step δ Y B k M N ω))
      (R * Real.exp (d*t) / 2) :=
  restrict_bound (contract p.brownian hδ hR hd hd' (g.seen (p.seenOn T) my) my
    h.estimate k ht M N) (ℱ.le _ _ (g.meas t ht.1))

theorem improve (p : Solution P ℱ X B c) (q : Solution P ℱ Y B' c)
    (h0 : X 0 =ᵐ[P] Y 0) (he : Agree (P := P) B B')
    (g : Guard P ℱ X δ S) (f : Guard P ℱ Y δ S)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (hR : 0 ≤ R) (hd : 0 < d) (hd' : 4 * budget c δ T ≤ d)
    (h : Error P X Y S T d R) : Error P X Y S T d (R/2) := by
  intro k t ht
  let M := Mesh.uniform t
  have H := Driver.sub (g.limit p Y ht.1 k M) (f.limit q Y ht.1 k M)
  have e : replaceOn S Y Y = Y := by
    funext a ω; simp [replaceOn]
  rw [e] at H
  rw [show R / 2 * Real.exp (d*t) = R * Real.exp (d*t) / 2 by ring]
  refine Bound.limit (local_step p g hδ hR hd hd' (q.seenOn T) h k ht M) (h k t ht).mem ?_
  refine H.congr' (.of_forall fun N => ?_) ?_
  · filter_upwards [agree_step he ht.1 Y δ k M N] with ω hw
    by_cases hx : ω ∈ S t <;> simp [hx,hw]
  filter_upwards [h0] with ω hw
  by_cases hx : ω ∈ S t <;> simp [hx,hw]

end FlagAreas.StrongRadial
