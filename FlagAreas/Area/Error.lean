module

public import FlagAreas.Area.Jets

/-! A smooth cutoff of the angle increment minus the affine Itô sum. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Area

/-- The first coordinate is the column overlap, the second is the pivot ratio. -/
def raw (p : ℂ × ℂ) : ℝ := (Complex.log p.2).im + (p.1 / p.2).im

private theorem divide {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {f g : E → ℂ} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (h : g x ≠ 0) :
    ContDiffAt ℝ 2 (fun p => f p / g p) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)


theorem smooth_raw : ∃ K : ℂ × ℂ → ℝ, ContDiff ℝ 2 K ∧ K =ᶠ[𝓝 (1,1)] raw := by
  have hc : ContDiffAt ℝ 2 raw (1,1) := by
    have H : ContDiffAt ℝ 2 (fun p : ℂ × ℂ => Complex.log p.2) (1,1) :=
      ((Complex.contDiffAt_log one_mem_slitPlane).restrict_scalars ℝ).comp
        (g := Complex.log) (f := Prod.snd) (1,1) contDiffAt_snd
    exact (Complex.imCLM.contDiff.contDiffAt.comp (1,1) H).add
      (Complex.imCLM.contDiff.contDiffAt.comp (1,1)
        (divide (x := ((1,1) : ℂ × ℂ)) contDiffAt_fst contDiffAt_snd (by simp)))
  obtain ⟨K, hK, he⟩ := extend_test
    (Complex.ofRealCLM.contDiff.contDiffAt.comp (1,1) hc)
  refine ⟨fun p => (K p).re, Complex.reCLM.contDiff.comp hK, ?_⟩
  filter_upwards [he] with p hp
  simp [hp]

def kernel := smooth_raw.choose

theorem kernel_smooth : ContDiff ℝ 2 kernel := smooth_raw.choose_spec.1

theorem kernel_local : kernel =ᶠ[𝓝 (1,1)] raw := smooth_raw.choose_spec.2

@[simp] theorem kernel_one : kernel (1,1) = 0 := by
  rw [kernel_local.self_of_nhds]
  simp [raw]

def cutoff (δ : ℝ) (hd : 0 < δ) : ContDiffBump (0 : ℂ) :=
  ⟨δ/2, δ, half_pos hd, half_lt_self hd⟩

variable {n : ℕ}

def overlap (M N : Mat n) (j : Fin n) : ℂ := ∑ i, conj (M i j) * N i j

@[simp] theorem overlap_self (V : Frame n) (j : Fin n) :
    overlap V V j = 1 := by simpa [overlap] using column_pair V j j

def error (r j : Fin n) (δ : ℝ) (hd : 0 < δ) (p : Mat n × Mat n) : ℝ :=
  (1 - cutoff δ hd (p.1 r j)) * kernel (overlap p.1 p.2 j, p.2 r j / p.1 r j)

theorem error_self (r j : Fin n) {δ : ℝ} (hd : 0 < δ) (V : Frame n) :
    error r j δ hd (V,V) = 0 := by
  by_cases h : V r j = 0
  · simp [error, h, (cutoff δ hd).eventuallyEq_one.self_of_nhds]
  · simp [error, div_self h]

theorem overlap_smooth (j : Fin n) :
    ContDiff ℝ 2 (fun p : Mat n × Mat n => overlap p.1 p.2 j) := by
  apply ContDiff.sum
  intro i _
  have he := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff (n := 2)
  exact (Complex.conjCLE.contDiff.comp (he.comp contDiff_fst)).mul (he.comp contDiff_snd)

theorem error_smooth (r j : Fin n) {δ : ℝ} (hd : 0 < δ) : ContDiff ℝ 2 (error r j δ hd) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have he := (Matrix.entryLinearMap ℝ ℂ r j).toContinuousLinearMap.contDiff (n := 2)
  have hl : ContDiff ℝ 2 (fun q : Mat n × Mat n => q.1 r j) := he.comp contDiff_fst
  have hr : ContDiff ℝ 2 (fun q : Mat n × Mat n => q.2 r j) := he.comp contDiff_snd
  by_cases h : p.1 r j = 0
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have H := hl.continuous.tendsto p
    rw [h] at H
    filter_upwards [H.eventually (cutoff δ hd).eventuallyEq_one] with q hq
    simp [error, hq]
  · exact (contDiffAt_const.sub ((cutoff δ hd).contDiffAt.comp p hl.contDiffAt)).mul
      (kernel_smooth.contDiffAt.comp p
        ((overlap_smooth j).contDiffAt.prodMk (divide (x := p) hr.contDiffAt hl.contDiffAt h)))


theorem overlap_flow (V : Frame n) (H : Mat n) (j : Fin n) (t : ℝ) :
    overlap V (flow V H t) j = flow 1 H t j j := by
  have he : (V : Mat n)ᴴ * (V : Mat n) = 1 := Matrix.mem_unitaryGroup_iff'.mp V.property
  change ((V : Mat n)ᴴ * ((V : Mat n) * NormedSpace.exp (t • H))) j j =
    ((1 : Mat n) * NormedSpace.exp (t • H)) j j
  rw [← mul_assoc, he]

theorem overlap_jet (V : Frame n) (H : Mat n) (j : Fin n) (hh : Horizontal H) :
    Jet (fun s => overlap V (flow V H s) j) 1 0 ((H^2) j j) := by
  have he (A : Mat n) : entry ((1 : Frame n) j) j A = A j j := by
    change ((1 : Mat n) * A) j j = _
    rw [one_mul]
  simp_rw [overlap_flow]
  have h := entry_flow (1 : Frame n) H j j
  rw [he, he, hh j] at h
  simpa using h

theorem kernel_jet {f g : ℝ → ℂ} {w b c : ℂ} (h : Jet f 1 0 w) (k : Jet g 1 b c) :
    Jet (fun t => kernel (f t, g t)) 0 0 (w + b^2).im := by
  have hp := k.phase 0 one_ne_zero
  simp only [localPhase, zero_add, div_one] at hp
  have H := hp.add (h.quotient k).imag
  have he : (c - b^2).im + (w - c + 2 * b^2).im = (w + b^2).im := by
    rw [← add_im]; congr 1; ring
  rw [he, one_im, zero_add, neg_im, add_neg_cancel] at H
  apply H.congr
  have ht := (h.velocity.prodMk k.velocity).continuousAt.tendsto
  simp only [h.value, k.value] at ht
  exact ht.eventually kernel_local

theorem error_jet (V : Frame n) (H : Mat n) (r j : Fin n) (hh : Horizontal H)
    {δ : ℝ} (hd : 0 < δ) :
    Jet (fun t => error r j δ hd (V,flow V H t)) 0 0
      ((1 - cutoff δ hd (V r j)) * ((H^2) j j + (entry (V r) j H / V r j)^2).im) := by
  by_cases hv : V r j = 0
  · have hc : cutoff δ hd (V r j) = 1 := by rw [hv]; exact (cutoff δ hd).eventuallyEq_one.self_of_nhds
    simp only [error, hc, sub_self, zero_mul]
    exact ⟨rfl, Eventually.of_forall fun _ => differentiableAt_const _, hasDerivAt_const _ _,
      by simp; exact hasDerivAt_const _ _⟩
  · have H' := (kernel_jet (overlap_jet V H j hh) ((entry_flow V H r j).normalize hv)).scale
      (1 - cutoff δ hd (V r j))
    simp only [mul_zero] at H'
    exact H'

end FlagAreas.Area
