module

public import FlagAreas.Driver.Weight
public import FlagAreas.Driver.FiniteVariation

/-! Subtract the first-order noise from a general smooth two-point increment. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

abbrev Coefficients (n : ℕ) := Fin n → Fin n → Mat n → ℝ

variable {F : Mat n × Mat n → ℝ} {K : Coefficients n}
    {w : Frame n → Fin n → Fin n → ℝ} {g : Frame n → ℝ}
    {B : Noise n Ω} [IsProbabilityMeasure P]

theorem jet_sum {ι : Type*} (I : Finset ι) {Y : ι → ℝ → ℝ} {v : ι → ℝ}
    (h : ∀ i, Jet (Y i) 0 (v i) 0) :
    Jet (fun s => ∑ i ∈ I, Y i s) 0 (∑ i ∈ I, v i) 0 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨rfl,.of_forall fun _ => differentiableAt_const _,hasDerivAt_const _ _,
      by simp; exact hasDerivAt_const _ _⟩
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    simpa using (h i).add ih

def firstOrder (K : Coefficients n) (z : Mat n × Mat n) :=
  ∑ i, ∑ j, weighted (K i j) (increment (direction i j)) z

def remainderTerm (F : Mat n × Mat n → ℝ) (K : Coefficients n) (z : Mat n × Mat n) :=
  F z - firstOrder K z

def velocity (K : Coefficients n) (V : Frame n) (L : Mat n) :=
  ∑ i, ∑ j, K i j V * metric (direction i j) L

theorem remainderTerm_smooth (hF : ContDiff ℝ 2 F) (hK : ∀ i j, ContDiff ℝ 2 (K i j)) :
    ContDiff ℝ 2 (remainderTerm F K) := by
  apply hF.sub
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ((hK i j).comp contDiff_fst).mul (increment_smooth _)

theorem remainderTerm_diag (hF : ∀ V : Frame n, F (V,V) = 0) (V : Frame n) :
    remainderTerm F K (V,V) = 0 := by simp [remainderTerm,firstOrder,weighted,increment_zero,hF]

theorem first_jet (K : Coefficients n) (V : Frame n) {L : Mat n} (hL : Skew L) :
    Jet (fun s => firstOrder K (V,flow V L s)) 0 (velocity K V L) 0 := by
  unfold firstOrder velocity
  apply jet_sum
  intro i
  apply jet_sum
  intro j
  simpa only [weighted,mul_zero] using
    (increment_jet (direction_skew i j) hL V).scale (K i j V)

theorem remainderTerm_centered (hD : ∀ i j, Skew (D i j))
    (h : ∀ (V : Frame n) i j, Jet (fun s => F (V,flow V (D i j) s))
      0 (velocity K V (D i j)) (w V i j))
    (hw : ∀ V, (∑ i, ∑ j, w V i j) / 2 = g V) : Centered D (remainderTerm F K) g := by
  refine centered_of_jets (w := w) ?_ hw
  intro V i j
  simpa [remainderTerm,sub_eq_add_neg] using (h V i j).add
    ((first_jet K V (hD i j)).scale (-1))


def itoSum (K : Coefficients n) (U : ℝ → Ω → Frame n) (B : Noise n Ω)
    (M : Mesh T) (N : ℕ) (x : Ω) := ∑ i, ∑ j, ito (K i j) U (B i j) M N x

theorem close_diff {V W : ℕ → Ω → ℝ} :
    Close P V W ↔ TendstoInMeasure P (fun N x => V N x - W N x) atTop (fun _ => 0) := by
  simp [Close,tendstoInMeasure_iff_measureReal_norm]

theorem Developed.approximate (b : Developed P ℱ U B) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hK : ∀ i j, ContDiff ℝ 2 (K i j))
    (ht : 0 ≤ T) (M : Mesh T) :
    Close P (itoSum K U B M) (meshSum (view (firstOrder K)) U M) := by
  have H := sum Finset.univ fun i _ => sum Finset.univ fun j _ =>
    close_diff.mp ((b i j).ito_close (hK i j) (increment_smooth _) (increment_zero _) p hp ht M)
  simp only [Finset.sum_const_zero,Finset.sum_sub_distrib] at H
  apply close_diff.mpr
  apply H.congr_left
  intro N
  filter_upwards with x
  unfold itoSum
  congr 1
  simp only [meshSum,increments,view,firstOrder]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]

theorem Developed.decompose (b : Developed P ℱ U B) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hD : ∀ i j, Skew (D i j))
    (hF : ContDiff ℝ 2 F) (hz : ∀ V : Frame n, F (V,V) = 0)
    (hK : ∀ i j, ContDiff ℝ 2 (K i j)) (hg : Continuous g)
    (h : ∀ (V : Frame n) i j, Jet (fun s => F (V,flow V (D i j) s))
      0 (velocity K V (D i j)) (w V i j))
    (hw : ∀ V, (∑ i, ∑ j, w V i j) / 2 = g V)
    (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (fun N x => meshSum (view F) U M N x - itoSum K U B M N x)
      atTop (timeIntegral g U T) := by
  have H := (remainderTerm_centered hD h hw).converges p hp (remainderTerm_smooth hF hK)
    (remainderTerm_diag hz) hg ht M
  have L := sub H (close_diff.mp (b.approximate p hp hK ht M))
  simp only [sub_zero] at L
  apply L.congr_left
  intro N
  filter_upwards with x
  simp only [meshSum,increments,view,remainderTerm,Finset.sum_sub_distrib]
  ring


def change (φ : Mat n → ℝ) (z : Mat n × Mat n) := φ z.2 - φ z.1

def Equation (P : Measure Ω) (U : ℝ → Ω → Frame n) (B : Noise n Ω)
    (φ : Mat n → ℝ) (K : Coefficients n) (g : Frame n → ℝ) :=
  ∀ T, 0 ≤ T → ∀ M : Mesh T, TendstoInMeasure P (itoSum K U B M) atTop
    (fun x => φ (U T x) - φ (U 0 x) - timeIntegral g U T x)

theorem Developed.equation (b : Developed P ℱ U B) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hD : ∀ i j, Skew (D i j))
    {φ : Mat n → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hK : ∀ i j, ContDiff ℝ 2 (K i j)) (hg : Continuous g)
    (h : ∀ (V : Frame n) i j, Jet (fun s => change φ (V,flow V (D i j) s))
      0 (velocity K V (D i j)) (w V i j))
    (hw : ∀ V, (∑ i, ∑ j, w V i j) / 2 = g V) :
    Equation P U B φ K g := by
  intro T ht M
  have H := b.decompose p hp hD (F := change φ)
    ((hφ.comp contDiff_snd).sub (hφ.comp contDiff_fst)) (fun V => sub_self _)
    hK hg h hw ht M
  let Y x := φ (U T x) - φ (U 0 x)
  have he : TendstoInMeasure P (fun _ : ℕ => Y) atTop Y := by
    simp [tendstoInMeasure_iff_measureReal_norm]; intro ε he; simp [he.not_ge]
  refine (sub he H).congr' ?_ .rfl
  filter_upwards [M.finish] with N hN
  filter_upwards with x
  simp only [meshSum,increments,view,change,Y]
  rw [Finset.sum_range_sub (fun j => φ (U (M.time N j) x)),M.start,hN,sub_sub_cancel]

end FlagAreas.Driver
