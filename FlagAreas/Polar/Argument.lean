module

public import FlagAreas.Polar.Drift
public import FlagAreas.Rotate.Vanishing

/-! Local logarithmic increments of the pivot entries and their two derivatives. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Polar

open Driver Rotate

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {r : Fin n} {φ : Mat n → ℝ} {K : Coefficients n} {δ : ℝ}



variable {F : Family n} {d : Rates n} {Y : Noise n Ω}

variable (r k : Fin n)

def argStep (z : Mat n × Mat n) : ℝ :=
  if pivotProduct r z.1 = 0 then 0 else
    let a := overlap z.1 z.2 k
    let b := z.2 r k / z.1 r k
    kernel 1 (a,b) + (conj a * b).im

theorem arg_eq {V W : Mat n} (hv : pivotProduct r V ≠ 0)
    (he : kernel 1 (overlap V W k,W r k / V r k) = raw 1 (overlap V W k,W r k / V r k)) :
    argStep r k (V,W) = (Complex.log (W r k / V r k)).im := by
  simp [argStep,hv,he,raw]
  ring

theorem arg_local : LocalPair r (argStep r k) := by
  constructor
  · intro z hz
    have H := (pivotProduct_smooth r).continuous.comp
      (continuous_fst (Y := Mat n))
    have ha := (overlap_smooth k).contDiffAt (x := z)
    have h₁ := ((eval_smooth r k).comp contDiff_fst).contDiffAt (x := z)
    have h₂ := ((eval_smooth r k).comp contDiff_snd).contDiffAt (x := z)
    have hb : ContDiffAt ℝ 2 (fun p : Mat n × Mat n => p.2 r k / p.1 r k) z := by
      simp only [div_eq_mul_inv]
      exact h₂.mul (h₁.inv ((pivotProduct_ne r z.1).mp hz k))
    have hg := ((kernel_smooth 1).contDiffAt.comp z (ha.prodMk hb)).add
      (Complex.imCLM.contDiff.contDiffAt.comp z
        ((Complex.conjCLE.contDiff.contDiffAt.comp z ha).mul hb))
    apply hg.congr_of_eventuallyEq
    filter_upwards [H.continuousAt.eventually_ne hz] with p hp
    simp [argStep,show pivotProduct r p.1 ≠ 0 from hp]
  · intro z hz; simp [argStep,hz]
  · intro V
    by_cases h : pivotProduct r V = 0
    · simp [argStep,h]
    simp [argStep,h,div_self ((pivotProduct_ne r V).mp h k)]

theorem arg_jet (hD : Standard D) (V : Frame n) (hv : InChart V r) (i j : Fin n) :
    Jet (fun s => argStep r k (V,flow V (D i j) s)) 0
      (velocity (angleField r k) V (D i j)) (turn r k D V i j) := by
  rw [vel hD _ _ _ _ (fun H => (entry (V r) k H / V r k).im) (by simp) rfl]
  apply ((entry_flow V (D i j) r k).phase 0 (hv k)).congr
  have ha := (overlap_smooth k).continuous.continuousAt.comp
    (continuousAt_const (y := (V : Mat n)) |>.prodMk (flow_deriv V (D i j) 0).continuousAt)
  have hb := ((entry_flow V (D i j) r k).velocity.continuousAt.div_const (V r k))
  have H : Tendsto (fun s => (overlap V (flow V (D i j) s) k,
      flow V (D i j) s r k / V r k)) (𝓝 0) (𝓝 (1,1)) := by
    have hh := ha.prodMk_nhds hb
    simpa [Function.comp_def,div_self (hv k)] using hh
  filter_upwards [H.eventually (kernel_local 1)] with s hs
  rw [arg_eq r k ((pivotProduct_ne r V).mpr hv) hs,localPhase,zero_add]


theorem arg_limit (p : ContinuousFrame P ℱ U) (hi : Inside P U r) (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (meshSum (view (argStep r k)) U M) atTop
      (fun x => wind (rowPath U r) T x k) := by
  apply tendstoInMeasure_of_tendsto_ae
    (fun N => (((arg_local r k).meas p ht M N).mono (ℱ.le _) le_rfl).aestronglyMeasurable)
  filter_upwards [p.paths,hi] with x hx h'
  let z (s : ℝ) := U s x r k
  have hc : ContinuousOn z (Ici 0) :=
    (eval_smooth r k).continuous.comp_continuousOn (continuous_subtypeVal.comp_continuousOn hx)
  obtain ⟨L,hL,_,he⟩ := log_lift hc (fun t h => h' t h k)
  have he' : ∀ s ∈ Icc 0 T, Complex.exp (L s) = z s := fun s h => he s h.1
  apply tendsto_const_nhds.congr'
  filter_upwards [mesh_kernel 1 r k x M ht (hx.mono Icc_subset_Ici_self) (fun s h => h' s h.1),
    M.angle_eventually ht hL.continuousOn he'] with N hN hA
  change increment z (max T 0) = _
  rw [max_eq_left ht,increment_eq ht hL.continuousOn he',← hA]
  symm
  exact Finset.sum_congr rfl fun j hj => arg_eq r k
    ((pivotProduct_ne r _).mpr (h' _ (M.nonneg ht N j))) (hN j (Finset.mem_range.mp hj))

end FlagAreas.Polar
