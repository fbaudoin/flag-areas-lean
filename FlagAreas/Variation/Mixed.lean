module

public import FlagAreas.Variation.Polar
public import FlagAreas.Joint.Mixed

/-! Mixed products of chart increments and local two-point observables. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Variation

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {M : Mesh T} {r : Fin n} [IsProbabilityMeasure P]

open Rotate (LocalPair trim)
variable {f g : Mat n × Mat n → ℝ} {K L : Coefficients n}
    {v w : Frame n → Fin n → Fin n → ℝ}


theorem mixed_limit {φ : Mat n → ℝ} (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hi : Inside P U r) (hφ : Smooth r φ) (hψ : LocalPair r g)
    (hK : ∀ i j, Smooth r (K i j)) (hL : ∀ i j, Smooth r (L i j))
    (hf : ∀ V : Frame n, InChart V r → ∀ i j,
      Jet (fun s => Driver.change φ (V,flow V (D i j) s)) 0 (velocity K V (D i j)) (v V i j))
    (hg : ∀ V : Frame n, InChart V r → ∀ i j,
      Jet (fun s => g (V,flow V (D i j) s)) 0 (velocity L V (D i j)) (w V i j))
    (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (meshSum (view (fun z => Driver.change φ z * g z)) U M) atTop
      (timeIntegral (energy D K L) U T) := by
  let F (k : ℕ) (z : Mat n × Mat n) := cutChange r (scale_pos k) φ z * trim r g k z
  let R (k : ℕ) := energy D (cutField r (scale_pos k) K) (cutField r (scale_pos k) L)
  have hz (k : ℕ) : TendstoInMeasure P (meshSum (view (F k)) U M) atTop
      (timeIntegral (R k) U T) := by
    have H : Centered D (F k) (R k) := by
      refine centered_of_jets (fun V i j => Stratonovich.product_jet
        (cut_jet (scale_pos k) (fun h => hf V h i j)) (trimmed_jet k hg V i j)) ?_
      intro V
      simp only [R,energy,cut_velocity,← Finset.mul_sum]
      ring
    have hc : ContDiff ℝ 2 (cutChange r (scale_pos k) φ) := by
      have K := hφ.truncate (half_pos (scale_pos k))
      exact ((mask_smooth r (scale_pos k)).comp contDiff_fst).mul
        ((K.comp contDiff_snd).sub (K.comp contDiff_fst))
    apply H.converges p hp (hc.mul (hψ.trim_smooth k)) (fun V => by
      simp [F,cutChange,Driver.weighted,Driver.change]) _ ht M
    have Hc {J : Coefficients n} (h : ∀ i j, Smooth r (J i j)) (i j : Fin n) :
        Continuous (fun V : Frame n => cutField r (scale_pos k) J i j V) :=
      ((h i j).truncate (scale_pos k)).continuous.comp continuous_subtypeVal
    have Hk := Hc hK
    have Hl := Hc hL
    unfold R energy velocity
    fun_prop
  apply localize p hi ht hz
  intro k N x hx
  constructor
  · apply Finset.sum_congr rfl
    intro l hl
    have h := hx _ (M.mem ht (Finset.mem_range.mp hl).le)
    have h' := hx _ (M.mem ht (Finset.mem_range.mp hl))
    have hd := scale_pos k
    simp only [increments,view,F,trim,cutChange,Driver.weighted,Driver.change,Driver.truncate,
      mask_one hd h,mask_one (half_pos hd) ((half_le_self hd.le).trans h),
      mask_one (half_pos hd) ((half_le_self hd.le).trans h'),one_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht] at hs
  simp only [R,energy,cut_velocity,mask_one (scale_pos k) (hx s hs),one_mul]


theorem mixed_steps {φ : Mat n → ℝ} {Y : ℝ → Ω → ℝ} {Z : Ω → ℝ}
    (p : ContinuousFrame P ℱ U) (ht : 0 ≤ T) (hg : LocalPair r g)
    (hx : ∀ s, 0 ≤ s → Measurable (observe φ U s)) (hy : ∀ s, 0 ≤ s → Measurable (Y s))
    (hY : Steps P U M Y g)
    (h : TendstoInMeasure P (meshSum (view (fun z => Driver.change φ z * g z)) U M)
      atTop Z) :
    TendstoInMeasure P (Stratonovich.bracket (observe φ U) Y M) atTop Z := by
  refine steps_limit_of_meas ht ?_ hx hy (f := Driver.change φ)
    (.of_forall fun _ => .of_forall fun _ _ _ => rfl) hY h
  intro N
  apply Finset.measurable_fun_sum
  intro i _
  have H (l : ℕ) := (frame_observed p _ (M.nonneg ht N l)).mono (ℱ.le _)
  have he : Measurable (fun x => view g (U (M.time N i) x) (U (M.time N (i+1)) x)) := by
    apply measurable_of_tendsto_metrizable' atTop (fun k =>
      ((Driver.view_cont (hg.trim_smooth k)).comp_stronglyMeasurable
        ((H i).prodMk (H (i+1)))).measurable)
    apply tendsto_pi_nhds.mpr
    intro x
    exact tendsto_const_nhds.congr' ((hg.eventually _).mono fun _ he => he.symm)
  exact ((hx _ (M.nonneg ht N (i+1))).sub (hx _ (M.nonneg ht N i))).mul he

end FlagAreas.Variation
