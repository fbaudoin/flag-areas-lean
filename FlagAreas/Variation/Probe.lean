module

public import FlagAreas.Variation.Bracket
public import FlagAreas.Algebra.Complex

/-! Real-linear probes of affine coordinates. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Variation

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {M : Mesh T} {r : Fin n} [IsProbabilityMeasure P]

abbrev Probe := ℂ →L[ℝ] ℝ
variable (r k m' j l : Fin n) (L R : Probe)


theorem ratio_direction (hd : Standard D) (V : Frame n) (hv : InChart V r) (a b : Fin n) :
    Jet (fun s => Driver.change (ratio r k j L) (V,flow V (D a b) s)) 0
      (ratioField r k j L a b V) (L (affineAccel V r k j a b)) := by
  have H := ratio_jet r k j L hd V hv a b
  suffices velocity (ratioField r k j L) V (D a b) = ratioField r k j L a b V by
    rwa [this] at H
  rcases hd a b with e|⟨rfl,e⟩
  · rw [e,velocity_direction]
  rw [e,ratio_field,affineNoise,noise_diagonal]
  split
  · next h =>
      subst a
      simp [projected_eq V r hv,velocity,metric]
  simp [velocity,metric]

def probed (L R : Probe) (X Y : ℝ → Ω → ℂ) (M : Mesh T) (N : ℕ) (x : Ω) :=
  ∑ i ∈ Finset.range (M.size N),
    L (X (M.time N (i+1)) x - X (M.time N i) x) *
    R (Y (M.time N (i+1)) x - Y (M.time N i) x)

def coord (r k j : Fin n) (U : ℝ → Ω → Frame n) (s : ℝ) (x : Ω) :=
  chart (U s x) r k j

def symbol (r k m' j l : Fin n) (L R : Probe) (V : Frame n) :=
  ∑ a, ∑ b, L (affineNoise V r k j a b) * R (affineNoise V r m' l a b)

theorem symbol_eq :
    symbol r k m' j l L R = rate (ratioField r k j L) (ratioField r m' l R) := by
  funext V
  simp only [rate,ratio_field,symbol]

theorem real_limit (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hi : Inside P U r) (hd : Standard D) (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (probed L R (coord r k j U) (coord r m' l U) M) atTop
      (timeIntegral (symbol r k m' j l L R) U T) := by
  rw [symbol_eq]
  have H := covariation p hp hi (ratio_smooth r k j L) (ratio_smooth r m' l R)
    (ratioField_smooth r k j L) (ratioField_smooth r m' l R)
    (ratio_direction r k j L hd) (ratio_direction r m' l R hd) ht M
  refine TendstoInMeasure.congr_left (fun N => ae_of_all _ fun x => ?_) H
  simp only [Stratonovich.bracket,observe,ratio,probed,coord,chart,Matrix.of_apply,map_sub]

omit m in
theorem symbol_cont {x : Ω} (hc : ContinuousOn (fun s => U s x) (Ici 0))
    (hi : ∀ s, 0 ≤ s → InChart (U s x) r) :
    ContinuousOn (fun s => symbol r k m' j l L R (U s x)) (Ici 0) := by
  rw [symbol_eq]
  have H {f : Mat n → ℝ} (hf : Smooth r f) :
      ContinuousOn (fun t => f (U t x)) (Ici 0) := by
    have H' : ContinuousOn (fun t => (U t x : Mat n)) (Ici 0) :=
      continuous_subtypeVal.comp_continuousOn hc
    exact fun s hs => ((hf _ ((pivotProduct_ne r _).mpr (hi s hs))).continuousAt.tendsto).comp (H' s hs)
  have hK (a b : Fin n) := H (ratioField_smooth r k j L a b)
  have hL (a b : Fin n) := H (ratioField_smooth r m' l R a b)
  unfold rate
  fun_prop

end FlagAreas.Variation
