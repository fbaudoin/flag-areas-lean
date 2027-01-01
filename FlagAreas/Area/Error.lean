module

public import FlagAreas.Area.Jets

/-! A smooth cutoff of the angle increment minus the weighted endpoint sum. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Area

variable (a : ℝ)

/-- The first coordinate is the column overlap, the second is the pivot ratio. -/
def raw (p : ℂ × ℂ) : ℝ := (Complex.log p.2).im +
  ((1-a) * (p.1 / p.2).im + (-a) * (conj p.1 * p.2).im)

private theorem divide {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {f g : E → ℂ} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (h : g x ≠ 0) :
    ContDiffAt ℝ 2 (fun p => f p / g p) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)


theorem smooth_raw : ∃ K : ℂ × ℂ → ℝ, ContDiff ℝ 2 K ∧ K =ᶠ[𝓝 (1,1)] raw a := by
  have hc : ContDiffAt ℝ 2 (raw a) (1,1) := by
    have H : ContDiffAt ℝ 2 (fun p : ℂ × ℂ => Complex.log p.2) (1,1) :=
      ((Complex.contDiffAt_log one_mem_slitPlane).restrict_scalars ℝ).comp
        (g := Complex.log) (f := Prod.snd) (1,1) contDiffAt_snd
    exact (Complex.imCLM.contDiff.contDiffAt.comp (1,1) H).add
      ((contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp (1,1)
        (divide (x := ((1,1) : ℂ × ℂ)) contDiffAt_fst contDiffAt_snd (by simp)))).add
        (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp (1,1)
          ((Complex.conjCLE.contDiff.contDiffAt.comp (1,1) contDiffAt_fst).mul contDiffAt_snd))))
  obtain ⟨K, hK, he⟩ := extend_test
    (Complex.ofRealCLM.contDiff.contDiffAt.comp (1,1) hc)
  refine ⟨fun p => (K p).re, Complex.reCLM.contDiff.comp hK, ?_⟩
  filter_upwards [he] with p hp
  simp [hp]

def kernel := (smooth_raw a).choose

theorem kernel_smooth : ContDiff ℝ 2 (kernel a) := (smooth_raw a).choose_spec.1

theorem kernel_local : kernel a =ᶠ[𝓝 (1,1)] raw a := (smooth_raw a).choose_spec.2

@[simp] theorem kernel_one : kernel a (1,1) = 0 := by
  rw [(kernel_local a).self_of_nhds]
  simp [raw]

def cutoff (δ : ℝ) (hd : 0 < δ) : ContDiffBump (0 : ℂ) :=
  ⟨δ/2, δ, half_pos hd, half_lt_self hd⟩

variable {n : ℕ}

def overlap (M N : Mat n) (j : Fin n) : ℂ := ∑ i, conj (M i j) * N i j

@[simp] theorem overlap_self (V : Frame n) (j : Fin n) :
    overlap V V j = 1 := by simpa [overlap] using column_pair V j j

def error (r j : Fin n) (δ : ℝ) (hd : 0 < δ) (p : Mat n × Mat n) : ℝ :=
  (1 - cutoff δ hd (p.1 r j)) * kernel a (overlap p.1 p.2 j, p.2 r j / p.1 r j)

theorem error_self (r j : Fin n) {δ : ℝ} (hd : 0 < δ) (V : Frame n) :
    error a r j δ hd (V,V) = 0 := by
  by_cases h : V r j = 0
  · simp [error, h, (cutoff δ hd).eventuallyEq_one.self_of_nhds]
  · simp [error, div_self h]

theorem overlap_smooth (j : Fin n) :
    ContDiff ℝ 2 (fun p : Mat n × Mat n => overlap p.1 p.2 j) := by
  apply ContDiff.sum
  intro i _
  have he := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff (n := 2)
  exact (Complex.conjCLE.contDiff.comp (he.comp contDiff_fst)).mul (he.comp contDiff_snd)

theorem error_smooth (r j : Fin n) {δ : ℝ} (hd : 0 < δ) : ContDiff ℝ 2 (error a r j δ hd) := by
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
      ((kernel_smooth a).contDiffAt.comp p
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
    Jet (fun t => kernel a (f t, g t)) 0 0 (w.im + (1-2*a) * (b^2).im) := by
  have hp := k.phase 0 one_ne_zero
  simp only [localPhase, zero_add, div_one] at hp
  have hc := h.conjugate
  rw [map_one, map_zero] at hc
  have H := hp.add (((h.quotient k).imag.scale (1-a)).add
    ((hc.product k).imag.scale (-a)))
  simp only [one_im, mul_zero, add_zero, sub_im, add_im, neg_im, conj_im] at H
  have h₁ : b.im + ((1-a) * -b.im + -a * b.im) = 0 := by ring
  have h₂ : c.im - (b^2).im + ((1-a) * (w.im - c.im + (2*b^2).im) +
      -a * (-(w.im) + c.im)) = w.im + (1-2*a) * (b^2).im := by
    rw [two_mul, add_im]
    ring
  rw [h₁, h₂] at H
  apply H.congr
  have ht := (h.velocity.prodMk k.velocity).continuousAt.tendsto
  simp only [h.value, k.value] at ht
  exact ht.eventually (kernel_local a)

theorem error_jet (V : Frame n) (H : Mat n) (r j : Fin n) (hh : Horizontal H)
    {δ : ℝ} (hd : 0 < δ) :
    Jet (fun t => error a r j δ hd (V,flow V H t)) 0 0
      ((1 - cutoff δ hd (V r j)) * (((H^2) j j).im +
        (1-2*a) * ((entry (V r) j H / V r j)^2).im)) := by
  by_cases hv : V r j = 0
  · have hc : cutoff δ hd (V r j) = 1 := by rw [hv]; exact (cutoff δ hd).eventuallyEq_one.self_of_nhds
    simp only [error, hc, sub_self, zero_mul]
    exact ⟨rfl, Eventually.of_forall fun _ => differentiableAt_const _, hasDerivAt_const _ _,
      by simp; exact hasDerivAt_const _ _⟩
  · have H' := (kernel_jet a (overlap_jet V H j hh) ((entry_flow V H r j).normalize hv)).scale
      (1 - cutoff δ hd (V r j))
    simp only [mul_zero] at H'
    exact H'

end FlagAreas.Area
