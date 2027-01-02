module

public import FlagAreas.Unitary.HorizontalGreen
public import FlagAreas.Variation.Pair
public import FlagAreas.Immersion.Reconstruct

/-! Logarithmic phase of consecutive column overlaps along horizontal paths. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Transport

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

def localAngle (j : Fin n) (p : Mat n × Mat n) :=
  kernel 0 (overlap p.1 p.2 j,overlap p.1 p.2 j)

theorem angle_smooth (j : Fin n) : ContDiff ℝ 2 (localAngle j) :=
  (kernel_smooth 0).comp ((overlap_smooth j).prodMk (overlap_smooth j))

theorem angle_jet (V : Frame n) (i k j : Fin n) :
    Jet (fun s => localAngle j (V,flow V (horizontalDir i k) s)) 0 0 0 := by
  let H := horizontalDir i k
  have he : (H^2)ᴴ = H^2 := by
    have hs : Hᴴ = -H := horizontalDir_skew i k
    rw [sq,conjTranspose_mul,hs,neg_mul_neg]
  have hi := congrArg (fun M : Mat n => (M j j).im) he
  simp at hi
  have hz : ((H^2) j j).im = 0 := by linarith
  have K := overlap_jet V H j (horizontalDir_horizontal i k)
  simpa only [zero_pow (by decide : 2 ≠ 0),Complex.zero_im,mul_zero,add_zero,hz] using!
    kernel_jet 0 K K

theorem angle_zero (p : ContinuousFrame P ℱ U) (h : MatrixProblem horizontalDir P ℱ U)
    (ht : 0 ≤ T) (M : Mesh T) (j : Fin n) :
    TendstoInMeasure P (meshSum (view (localAngle j)) U M) atTop (fun _ => 0) := by
  have H : Driver.Centered horizontalDir (localAngle j) (fun _ => 0) :=
    Driver.centered_of_jets (fun V i k => angle_jet V i k j) (by simp)
  have e : Driver.timeIntegral (fun _ => 0) U T = fun _ => 0 := by funext; simp [Driver.timeIntegral]
  rw [← e]
  exact H.converges p h (angle_smooth j)
    (fun V => by simp [localAngle]) continuous_const ht M

theorem local_eq :
    ∀ᶠ z : ℂ in 𝓝 1, z ≠ 0 ∧ kernel 0 (z,z) = (Complex.log z).im := by
  have H : Tendsto (fun z : ℂ => (z,z)) (𝓝 1) (𝓝 (1,1)) :=
    tendsto_id.prodMk_nhds tendsto_id
  filter_upwards [H.eventually (kernel_local 0),eventually_ne_nhds one_ne_zero] with z hz hn
  exact ⟨hn,by simpa [raw,div_self hn] using hz⟩

theorem fine_overlap (V : ℝ → Frame n) (ht : 0 ≤ T) (M : Mesh T)
    (hp : ContinuousOn V (Icc 0 T)) (j : Fin n)
    {R : ℂ → Prop} (hr : ∀ᶠ z in 𝓝 (1 : ℂ), R z) :
    ∀ᶠ N in atTop, ∀ k, k < M.size N →
      R (overlap (V (M.time N k)) (V (M.time N (k+1))) j) := by
  let K := Icc 0 T
  let f (z : ℝ × ℝ) := overlap (V z.1) (V z.2) j
  have hv : ContinuousOn (fun t => (V t : Mat n)) K := continuous_subtypeVal.comp_continuousOn hp
  have hc : ContinuousOn f (K ×ˢ K) :=
    (overlap_smooth j).continuous.comp_continuousOn (hv.prodMap hv)
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp hr
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc) ε hε
  filter_upwards [M.fine ht δ hd] with N hN k hk
  have h₀ := M.mem ht hk.le
  have h₁ := M.mem ht (Nat.succ_le_of_lt hk)
  have he := hu _ (show (M.time N k,M.time N (k+1)) ∈ K ×ˢ K from ⟨h₀,h₁⟩)
    _ (show (M.time N k,M.time N k) ∈ K ×ˢ K from ⟨h₀,h₀⟩)
    (by simpa [Prod.dist_eq] using hN k hk)
  rw [show f (M.time N k,M.time N k) = 1 from overlap_self _ _] at he
  exact h he

theorem fine (V : ℝ → Frame n) (ht : 0 ≤ T) (M : Mesh T)
    (hp : ContinuousOn V (Icc 0 T)) (j : Fin n) :
    ∀ᶠ N in atTop, ∀ k, k < M.size N →
      let A := V (M.time N k)
      let B := V (M.time N (k+1))
      overlap A B j ≠ 0 ∧ localAngle j (A,B) = (Complex.log (overlap A B j)).im := by
  exact fine_overlap V ht M hp j local_eq

end FlagAreas.Transport
