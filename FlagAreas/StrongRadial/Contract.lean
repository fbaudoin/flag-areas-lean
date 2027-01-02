module

public import FlagAreas.StrongRadial.Bounds

/-! Weighted contraction for cutoff stochastic sums on arbitrary deterministic meshes. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongRadial

open FlagAreas.Strong (Bound)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ 𝒢 : Filtration ℝ≥0 m} {X Y : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t T d R δ : ℝ} {M : Mesh t}
    [IsProbabilityMeasure P] {c : Rates n}


def budget (c : Rates n) (δ T : ℝ) :=
  ((n : ℝ) * ∑ i : Fin n, ((n : ℝ) * ∑ j : Fin n, 4 * lip δ ^ 2 * (c (i,j) : ℝ))) +
    T * (2 * n:ℝ)^2

theorem budget_nonneg (c : Rates n) (δ : ℝ) (hT : 0 ≤ T) : 0 ≤ budget c δ T := by
  unfold budget; positivity

def step (δ : ℝ) (X : ℝ → Ω → Coord n) (B : Noise n Ω) (k : Fin n)
    (M : Mesh t) (N : ℕ) (ω : Ω) :=
  (∑ i, ∑ j, Strong.sum (fun s x => coeff δ k i j (X s x)) (B i j) M N (M.size N) ω) +
    left (fun s => drift k (X s ω)) M N

theorem contract (b : Brownian P ℱ B c) (hδ : δ ∈ Ioc (0:ℝ) 1) (hR : 0 ≤ R) (hd : 0 < d)
    (hd' : 4 * budget c δ T ≤ d) (mx : Seen ℱ X T) (my : Seen ℱ Y T)
    (h : Estimate P X Y T d R) (k : Fin n) (ht : t ∈ Icc 0 T) (M : Mesh t) (N : ℕ) :
    Bound P (fun ω => step δ X B k M N ω - step δ Y B k M N ω)
      (R * Real.exp (d*t) / 2) := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  let L (i j : Fin n) (s : ℝ) (ω : Ω) := coeff δ k i j (X s ω) - coeff δ k i j (Y s ω)
  let D (s : ℝ) (ω : Ω) := drift k (X s ω) - drift k (Y s ω)
  have H (i j : Fin n) : Bound P (Strong.sum (L i j) (B i j) M N (M.size N))
      ((4 * lip δ ^ 2 * (c (i,j) : ℝ)) * (R * (Real.exp (d*t) / d))) := by
    refine (Strong.noise_bound b hd ht.1 (R := 4 * lip δ ^ 2 * R) (by positivity)
      (H := L i j) ?_ ?_ i j M N).mono (le_of_eq (by ring))
    · intro s hs
      exact ((coeff_cont δ k i j).measurable.comp (mx s (sub hs))).sub
        ((coeff_cont δ k i j).measurable.comp (my s (sub hs)))
    exact fun s hs => diffusion_bound hδ ((mx s (sub hs)).mono (ℱ.le _) le_rfl)
      ((my s (sub hs)).mono (ℱ.le _) le_rfl) h (sub hs) k i j
  have K := Strong.drift_bound hd ht.1 ht.2 (R := (2 * n:ℝ)^2 * R) (by positivity)
    (H := D) (fun s hs => drift_bound h (sub hs) k) M N
  have e : (fun ω => step δ X B k M N ω - step δ Y B k M N ω) =
      fun ω => (∑ i, ∑ j, Strong.sum (L i j) (B i j) M N (M.size N) ω) +
        left (fun s => D s ω) M N := by
    funext ω
    simp only [step,L,D,Strong.sum,left,sub_mul,Finset.sum_sub_distrib]
    ring
  rw [e]
  refine ((Strong.family (fun i => Strong.family (H i))).add K).mono ?_
  simp_rw [← Finset.sum_mul,← mul_assoc (n : ℝ),← Finset.sum_mul]
  calc
    _ = (4 * budget c δ T / d) * (R * Real.exp (d*t) / 2) := by unfold budget; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hd).mpr hd')

end FlagAreas.StrongRadial
