module

public import FlagAreas.Manuscript.Flag
public import FlagAreas.Area.Prescribed

/-! The sign, stochastic integral convention and common area process of §4. -/

open Filter Topology MeasureTheory Set Complex FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Manuscript

open FlagAreas.Affine

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {r : Fin (n+1)}
    {X : ℝ → Ω → FullFlag (n+1)} {A D : ℝ → Ω → State (n+1)}

/-- Increment of the area one-form in the n free rows. -/
def areaStep (j : Fin (n+1)) (z w : Chart n) :=
  -(∑ i, conj (z (i,j)) * (w (i,j) - z (i,j))).im / (1 + radius z j)

theorem areaStep_complex (j : Fin (n+1)) (z w : Chart n) :
    (areaStep j z w : ℂ) =
      (∑ i, (z (i,j) * conj (w (i,j) - z (i,j)) -
        conj (z (i,j)) * (w (i,j) - z (i,j)))) / (2 * I) / ↑(1 + radius z j) := by
  let a := ∑ i, conj (z (i,j)) * (w (i,j) - z (i,j))
  have h : (∑ i, z (i,j) * conj (w (i,j) - z (i,j))) = conj a := by
    simp [a]
  rw [areaStep,Complex.ofReal_div,Finset.sum_sub_distrib,h]
  change ((↑(-a.im) : ℂ) / _) = (conj a - a) / (2 * I) / _
  congr 1
  rw [eq_div_iff (by exact mul_ne_zero two_ne_zero I_ne_zero)]
  apply Complex.ext <;> simp
  ring

theorem areaStep_eq (j : Fin (n+1)) (z w : FullFlag (n+1)) (r : Fin (n+1)) :
    areaStep j (small r z) (small r w) = leftStep r j (z.chart r) (w.chart r) := by
  let f (i : Fin (n+1)) := conj (z.chart r i j) * (w.chart r i j - z.chart r i j)
  have he : ∑ i ∈ Finset.univ.erase r, f i = ∑ i, f (r.succAbove i) := by
    apply add_left_cancel (a := f r)
    rw [Finset.add_sum_erase _ f (Finset.mem_univ _),Fin.sum_univ_succAbove _ r]
  unfold areaStep leftStep
  change _ = -(∑ i ∈ Finset.univ.erase r, f i).im /
    (1 + ∑ i ∈ Finset.univ.erase r, ‖coord r z (i,j)‖^2)
  rw [he,radius_omit]
  rfl

/-- a = 0 gives the Itô left sum, a = 1/2 the symmetric Stratonovich sum. -/
def areaSum (a : ℝ) (r j : Fin (n+1)) (X : ℝ → Ω → FullFlag (n+1))
    {T : ℝ} (M : Mesh T) (N : ℕ) (ω : Ω) :=
  ∑ k ∈ Finset.range (M.size N),
    let z := small r (X (M.time N k) ω)
    let w := small r (X (M.time N (k+1)) ω)
    (1-a) * areaStep j z w - a * areaStep j w z

omit m in
theorem areaSum_eq (a : ℝ) (r j : Fin (n+1)) (X : ℝ → Ω → FullFlag (n+1))
    {T : ℝ} (M : Mesh T) :
    areaSum a r j X M = partitionSum a r j (flagCoordinates X r) M := by
  funext N ω
  simp only [areaSum,partitionSum,endpointStep,flagCoordinates,areaStep_eq]

def AreaLimit (P : Measure Ω) (r : Fin (n+1)) (X : ℝ → Ω → FullFlag (n+1))
    (A : ℝ → Ω → State (n+1)) (a : ℝ) :=
  ∀ T, 0 ≤ T → ∀ j, TendstoInMeasure P (areaSum a r j X (Mesh.uniform T)) atTop
    (fun ω => A T ω j)

variable [IsProbabilityMeasure P]

theorem area_iff (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r) (a : ℝ) :
    AreaLimit P r X A a ↔ IsArea P r (flagCoordinates X r) A := by
  simp only [AreaLimit,areaSum_eq]
  constructor
  · intro h T ht j
    obtain ⟨_,_,_,_,s,_⟩ := Mixture.area_limit (by omega) P.toProbabilityMeasure (p.random_affine hi)
    exact (s.left T ht j).congr_right (tendstoInMeasure_ae_unique
      (s T ht (Mesh.uniform T) a j) (h T ht j))
  · exact fun h T ht j => h.all_sums (by omega) p hi T ht (Mesh.uniform T) a j

/-- One continuous adapted version of the stochastic integral. -/
structure WithArea (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (r : Fin (n+1))
    (X : ℝ → Ω → FullFlag (n+1)) (A : ℝ → Ω → State (n+1)) : Prop where
  diffusion : Normal.Diffusion P ℱ X
  initial : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r
  continuous : ∀ᵐ ω ∂P, ContinuousOn (fun t => A t ω) (Ici 0)
  adapted : ∀ t : ℝ≥0, Measurable[ℱ t] (A t)
  integral : AreaLimit P r X A (1/2)

theorem WithArea.ito (h : WithArea P ℱ r X A) (hn : 0 < n) :
    IsArea P r (flagCoordinates X r) A :=
  (area_iff hn h.diffusion h.initial _).mp h.integral

theorem WithArea.partitions (h : WithArea P ℱ r X A) (hn : 0 < n)
    (a T : ℝ) (ht : 0 ≤ T) (M : Mesh T) (j : Fin (n+1)) :
    TendstoInMeasure P (areaSum a r j X M) atTop (fun ω => A T ω j) := by
  rw [areaSum_eq]
  exact (h.ito hn).all_sums (by omega) h.diffusion h.initial T ht M a j

theorem WithArea.unique (h : WithArea P ℱ r X A) (k : WithArea P ℱ r X D) (hn : 0 < n) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → A t ω = D t ω :=
  Immersion.indistinguishable (h.ito hn) (k.ito hn) h.continuous k.continuous

theorem area_exists (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r) : ∃ A, WithArea P ℱ r X A := by
  obtain ⟨_,_,ha,hc,s,_⟩ := Mixture.area_limit (by omega) P.toProbabilityMeasure (p.random_affine hi)
  exact ⟨_,p,hi,hc.mono (fun _ h => h.continuousOn),ha,(area_iff hn p hi _).mpr s.left⟩

end FlagAreas.Manuscript
