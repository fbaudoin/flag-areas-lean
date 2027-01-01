module

public import FlagAreas.Rotate.Composition

/-! Rotating a matrix Brownian driver by a locally smooth row. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Rotate

open Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {r : Fin n} {φ : Mat n → ℝ} {K : Coefficients n} {δ : ℝ}


structure Regular (r : Fin n) (K : Coefficients n) : Prop where
  smooth : ∀ i j, Smooth r (K i j)
  outside : ∀ V, pivotProduct r V = 0 → ∀ i j, K i j V = 0

def row (K : Coefficients n) (V : Mat n) : Vector n := fun i => K i.1 i.2 V

def process (K : Coefficients n) (U : ℝ → Ω → Frame n) (t : ℝ) (x : Ω) :=
  row K (U t x)

theorem Regular.pair (h : Regular r K) : LocalPair r (Driver.firstOrder K) := by
  constructor
  · intro z hz
    unfold Driver.firstOrder
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    exact ((h.smooth i j z.1 hz).comp z contDiffAt_fst).mul (increment_smooth _).contDiffAt
  · intro z hz
    simp [Driver.firstOrder,Driver.weighted,h.outside z.1 hz]
  · intro V
    simp [Driver.firstOrder,Driver.weighted,Driver.increment_zero]

omit [IsProbabilityMeasure P] in
theorem Regular.observed (h : Regular r K) (p : ContinuousFrame P ℱ U) :
    Observed ℱ (process K U) := by
  intro t ht
  have H (k : ℕ) (i j : Fin n) :=
    ((((h.smooth i j).truncate (scale_pos k)).continuous.comp continuous_subtypeVal
      ).comp_stronglyMeasurable (frame_observed p t ht)).measurable
  let _ := ℱ t.toNNReal
  apply Measurable.of_eval
  intro i
  apply measurable_of_tendsto_metrizable' atTop (fun k => H k i.1 i.2)
  apply tendsto_pi_nhds.mpr
  intro x
  apply tendsto_const_nhds.congr'
  by_cases hv : pivotProduct r (U t x) = 0
  · simp [process,row,truncate,h.outside _ hv]
  filter_upwards [scale_zero.eventually (gt_mem_nhds (norm_pos_iff.mpr hv))] with k hk
  simp [process,row,truncate,mask_one (scale_pos k) (le_of_lt hk)]

theorem Regular.close (h : Regular r K) (b : Developed P ℱ U B) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hi : Inside P U r) (ht : 0 ≤ T) (M : Mesh T) :
    Close P (itoSum K U B M) (meshSum (view (Driver.firstOrder K)) U M) := by
  refine compare p hi ht M M (fun k => b.approximate p hp (K := cutField r (scale_pos k) K)
    (fun i j => (h.smooth i j).truncate _) ht M) ?_ ?_
  · intro k N x hx
    apply ito_eq
    intro i j l hl
    simp [cutField,truncate,mask_one (scale_pos k) (hx N l hl.le)]
  intro k N x hx
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [increments,view,Driver.firstOrder,Driver.weighted,cutField,truncate,
    mask_one (scale_pos k) (hx N j (Finset.mem_range.mp hj).le)]

omit m in
theorem running_eq (K : Coefficients n) (U : ℝ → Ω → Frame n) (B : Noise n Ω)
    (M : Mesh T) (N : ℕ) (x : Ω) :
    running (process K U) B 0 M N (M.size N) x = itoSum K U B M N x := by
  simp only [running,process,dot,row,add_zero,Driver.delta,itoSum,ito,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]

omit m in
theorem running_split (hs : 0 ≤ s) (ht : 0 ≤ T) (M : Mesh T) (R : ℝ → Ω → Vector n)
    (B : Noise n Ω) (N : ℕ) (x : Ω) :
    running R B 0 (prepend hs ht M) N ((prepend hs ht M).size N) x =
      running R B 0 (Mesh.uniform s) (N+1) (N+1) x + running R B s M N (M.size N) x := by
  simp only [running,prepend,add_zero]
  rw [Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have h := Finset.mem_range.mp hj
    rw [point_left s M h.le,point_left s M (Nat.succ_le_of_lt h)]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [point_right,add_assoc,point_right]


variable {X : ℝ → Ω → ℝ}

theorem Regular.interval (h : Regular r K) (b : Developed P ℱ U B) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hi : Inside P U r) (hx : Integral P ℱ U (Driver.firstOrder K) X)
    (hs : 0 ≤ s) (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (fun N => running (process K U) B s M N (M.size N))
      atTop (fun x => X (T+s) x - X s x) := by
  have H (t : ℝ) (ht : 0 ≤ t) (L : Mesh t) :
      TendstoInMeasure P (fun N => running (process K U) B 0 L N (L.size N)) atTop (X t) := by
    apply (near (h.close b p hp hi ht L) (hx.2 t ht L)).congr_left
    intro N
    exact .of_forall fun x => (running_eq K U B L N x).symm
  have hN : Tendsto (fun N : ℕ => N+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  apply (Driver.sub (H _ (add_nonneg ht hs) (prepend hs ht M))
    ((H _ hs (Mesh.uniform s)).comp hN)).congr_left
  intro N
  filter_upwards with x
  simp only [Function.comp_apply,running_split]
  exact add_sub_cancel_left _ _

theorem Regular.characteristic (h : Regular r K) (b : Developed P ℱ U B)
    (hb : Brownian P ℱ B c) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hi : Inside P U r) (hx : Integral P ℱ U (Driver.firstOrder K) X)
    (he : ∀ V : Frame n, InChart V r → rate c (row K V) = a)
    (hs : 0 ≤ s) (ht : s ≤ t) (hA : MeasurableSet[ℱ s.toNNReal] A) :
    (∫ x in A, wave (X t x - X s x) ∂P) = ↑(P.real A) * ↑(Real.exp (-a*(t-s))) := by
  have H := h.interval b p hp hi hx hs (sub_nonneg.mpr ht) (Mesh.uniform (t-s))
  rw [sub_add_cancel] at H
  exact final_mean hb (h.observed p) (fun u hu => hi.mono fun _ hy => he _ (hy u hu))
    hs (sub_nonneg.mpr ht) hA _ H

end FlagAreas.Rotate
