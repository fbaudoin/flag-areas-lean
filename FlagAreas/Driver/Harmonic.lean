module

public import FlagAreas.Driver.Local

/-! Local Itô equations for observables with zero generator in the affine chart. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {r : Fin n} {φ : Mat n → ℝ} {K : Coefficients n} {δ : ℝ}


def cutChange (r : Fin n) {δ : ℝ} (hd : 0 < δ) (φ : Mat n → ℝ) :=
  weighted (mask r hd) (change (truncate r (half_pos hd) φ))

def cutField (r : Fin n) {δ : ℝ} (hd : 0 < δ) (K : Coefficients n) : Coefficients n :=
  fun i j => truncate r hd (K i j)

theorem cut_velocity (r : Fin n) (hd : 0 < δ) (K : Coefficients n) (V : Frame n) (H : Mat n) :
    velocity (cutField r hd K) V H = mask r hd V * velocity K V H := by
  simp [velocity,cutField,truncate,Finset.mul_sum,mul_assoc]

theorem cut_jet (hd : 0 < δ) {V : Frame n} {H : Mat n} {v w : ℝ}
    (h : InChart V r → Jet (fun s => change φ (V,flow V H s)) 0 v w) :
    Jet (fun s => cutChange r hd φ (V,flow V H s)) 0
      (mask r hd V * v) (mask r hd V * w) := by
  by_cases hv : mask r hd V = 0
  · simp only [cutChange,weighted,hv,zero_mul]
    exact ⟨rfl,.of_forall fun _ => differentiableAt_const _,hasDerivAt_const _ _,
      by simp; exact hasDerivAt_const _ _⟩
  have he := mask_large hd hv
  have hh : InChart V r := (pivotProduct_ne r V).mp
    (norm_pos_iff.mp ((half_pos hd).trans he))
  have hc := (pivotProduct_smooth r).continuous.norm.continuousAt.comp
    (flow_deriv V H 0).continuousAt
  have hm : δ/2 < ‖pivotProduct r (flow V H 0)‖ := by rwa [flow_zero]
  have k := (h hh).scale (mask r hd V)
  rw [mul_zero] at k
  apply k.congr
  filter_upwards [hc.eventually (lt_mem_nhds hm)] with s hs
  simp only [cutChange,weighted,change,truncate,mask_one (half_pos hd) he.le,
    mask_one (half_pos hd) (le_of_lt (show δ/2 < ‖pivotProduct r (flow V H s)‖ from hs)),one_mul]

variable {w : Frame n → Fin n → Fin n → ℝ}

theorem Developed.harmonic (b : Developed P ℱ U B) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hD : ∀ i j, Skew (D i j)) (hi : Inside P U r)
    (hφ : Smooth r φ) (hK : ∀ i j, Smooth r (K i j))
    (h : ∀ (V : Frame n), InChart V r → ∀ i j, Jet (fun s => change φ (V,flow V (D i j) s))
      0 (velocity K V (D i j)) (w V i j))
    (hw : ∀ V, InChart V r → (∑ i, ∑ j, w V i j) = 0)
    (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (itoSum K U B M) atTop (fun x => φ (U T x) - φ (U 0 x)) := by
  let Z (k N : ℕ) (x : Ω) := meshSum (view (cutChange r (scale_pos k) φ)) U M N x -
    itoSum (cutField r (scale_pos k) K) U B M N x
  have hz (k : ℕ) : TendstoInMeasure P (Z k) atTop (fun _ => 0) := by
    have hd := scale_pos k
    have H := hφ.truncate (half_pos hd)
    have hc : ContDiff ℝ 2 (cutChange r hd φ) := ((mask_smooth r hd).comp contDiff_fst).mul
      ((H.comp contDiff_snd).sub (H.comp contDiff_fst))
    have L := b.decompose p hp hD hc (fun V => by simp [cutChange,weighted,change])
      (K := cutField r hd K) (fun i j => (hK i j).truncate hd)
      (g := fun _ => 0) continuous_const
      (w := fun V i j => mask r hd V * w V i j)
      (fun V i j => by rw [cut_velocity]; exact cut_jet hd (fun hv => h V hv i j))
      (fun V => by
        simp only [← Finset.mul_sum]
        by_cases hv : mask r hd V = 0
        · simp [hv]
        have hv' : InChart V r := (pivotProduct_ne r V).mp
          (norm_pos_iff.mp ((half_pos hd).trans (mask_large hd hv)))
        simp [hw V hv']) ht M
    exact L.congr_right (.of_forall fun x => by simp [timeIntegral])
  have L := local_zero p hi ht M (Y := fun N x =>
    φ (U T x) - φ (U 0 x) - itoSum K U B M N x) hz (by
      intro k
      filter_upwards [M.finish] with N hN x hx
      have hd := scale_pos k
      have HK : itoSum (cutField r hd K) U B M N x = itoSum K U B M N x := by
        apply ito_eq
        intro i j l hl
        simp [cutField,truncate,mask_one hd (hx N l hl.le)]
      unfold Z
      rw [HK]
      congr 1
      trans ∑ j ∈ Finset.range (M.size N),
        (φ (U (M.time N (j+1)) x) - φ (U (M.time N j) x))
      · apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have h1 := hx N j hj'.le
        have h2 := hx N (j+1) hj'
        simp [increments,view,cutChange,weighted,change,truncate,mask_one hd h1,
          mask_one (half_pos hd) ((half_lt_self hd).le.trans h1),
          mask_one (half_pos hd) ((half_lt_self hd).le.trans h2)]
      rw [Finset.sum_range_sub (fun j => φ (U (M.time N j) x)),M.start,hN])
  rw [tendstoInMeasure_iff_measureReal_norm] at L ⊢
  simp only [sub_zero] at L
  simpa only [norm_sub_rev (φ _ - φ _) _] using L

end FlagAreas.Driver
