module

public import FlagAreas.Polar.PairSum
public import FlagAreas.Immersion.System

/-! Affine and angular equations on the original nested flags. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Polar

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {r : Fin n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

open Driver Rotate
variable {Y B : Noise n Ω} {c : Rates n} {D : Directions n} {a : ℝ}

variable {X : ℝ → Ω → FullFlag n} {A : ℝ → Ω → State n}

def deltaAt (Y : Noise n Ω) (M : Mesh T) (N b : ℕ) (x : Ω) (i j : Fin n) :=
  Y i j (M.time N (b+1)) x - Y i j (M.time N b) x

def ratioRoot (W : FullFlag n) (r i j : Fin n) :=
  Real.sqrt (W.weights r i / W.weights r j)

theorem root_flag (V : Frame n) (r i j : Fin n) :
    ratioRoot (flag V) r i j = ‖V r i‖ / ‖V r j‖ := by
  simp [ratioRoot,flag_weights,weights,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq]

def chartSum (r k j : Fin n) (X : ℝ → Ω → FullFlag n) (Y : Noise n Ω)
    (M : Mesh T) (N : ℕ) (x : Ω) : ℂ :=
  ∑ b ∈ Finset.range (M.size N), ∑ i,
    let W := X (M.time N b) x
    let d := deltaAt Y M N b x
    (W.chart r k i - W.chart r k j) * ↑(ratioRoot W r i j) *
      (↑(gamma d i j) + ↑(xi d i j) * Complex.I)

def areaSum (r j : Fin n) (X : ℝ → Ω → FullFlag n) (Y : Noise n Ω)
    (M : Mesh T) (N : ℕ) (x : Ω) :=
  ∑ b ∈ Finset.range (M.size N), ∑ i,
    ratioRoot (X (M.time N b) x) r i j * xi (deltaAt Y M N b x) i j

theorem zero_delta (h : Brownian P ℱ Y (off n)) (ht : 0 ≤ T) (M : Mesh T)
    (N : ℕ) (j : Fin n) :
    ∀ᵐ x ∂P, ∀ b, deltaAt Y M N b x j j = 0 := by
  apply ae_all_iff.mpr
  intro b
  have K := h.law.coordinate_of_meas (fun _ hs i l => (h.adapted i l _ hs).mono (ℱ.le _) le_rfl)
    (M.nonneg ht N b) (M.step ht N b) j j
  have H := K.map_eq
  simp [off] at H
  have E : ∀ᵐ z ∂P.map (fun x => deltaAt Y M N b x j j), z = 0 := by
    unfold deltaAt
    rw [H]
    simp
  exact ae_of_ae_map K.aemeasurable E


theorem chart_limit (h : Immersion.System P ℱ r X A U B Y)
    (k j : Fin n) (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (chartSum r k j X Y M) atTop
      (fun x => (X T x).chart r k j - (X 0 x).chart r k j) := by
  refine (h.polar.affine_limit h.matrix.continuous h.horizontal (standard_horizontal n)
    (symmetric_off n) k j ht M).congr (fun N => ?_) ?_
  · filter_upwards [h.lift] with x hx
    unfold affineSum chartSum
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (M.size N))]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e := pair_sum r k j (U (M.time N b) x) (deltaAt Y M N b x)
    rw [← (hx _ (M.nonneg ht N b)).2.1,projection,flag_chart]
    simp only [root_flag]
    exact e
  filter_upwards [h.lift] with x hx
  rw [← (hx T ht).2.1,← (hx 0 le_rfl).2.1,projection,projection,flag_chart,flag_chart]

theorem area_limit (h : Immersion.System P ℱ r X A U B Y)
    (j : Fin n) (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (areaSum r j X Y M) atTop (fun x => A T x j) := by
  refine (h.polar.angular j T ht M).congr (fun N => ?_) ?_
  · filter_upwards [h.lift,zero_delta h.polar.brownian ht M N j] with x hx hz
    unfold itoSum ito areaSum
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (M.size N))]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e := angular_sum r j (U (M.time N b) x) (deltaAt Y M N b x)
    rw [hz,mul_zero,add_zero] at e
    simp only [← (hx _ (M.nonneg ht N b)).2.1,projection,root_flag]
    exact e
  filter_upwards [h.lift] with x hx
  rw [(hx T ht).2.2.1]


/-- The two equations in the proof of the cylindrical generator, with a
common Brownian family on the filtration of the given diffusion. -/
theorem coupled (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r)
    (s : IsArea P r (flagCoordinates X r) A)
    (c : ∀ᵐ x ∂P, ContinuousOn (fun t => A t x) (Ici 0))
    (ha : ∀ t : ℝ≥0, Measurable[ℱ t] (A t)) :
    ∃ Y : Noise n Ω, Brownian P ℱ Y (off n) ∧
      ∀ T, 0 ≤ T → ∀ M : Mesh T, ∀ j,
        (∀ k, TendstoInMeasure P (chartSum r k j X Y M) atTop
          (fun x => (X T x).chart r k j - (X 0 x).chart r k j)) ∧
        TendstoInMeasure P (areaSum r j X Y M) atTop (fun x => A T x j) := by
  obtain ⟨U,B,Y,h⟩ := Immersion.system hn p hi s c ha
  exact ⟨Y,h.polar.brownian,fun _ ht M j =>
    ⟨fun k => chart_limit h k j ht M,area_limit h j ht M⟩⟩

end FlagAreas.Polar
