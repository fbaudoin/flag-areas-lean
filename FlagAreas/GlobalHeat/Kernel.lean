module

public import FlagAreas.GlobalHeat.Overlap

/-! The Berger heat density on the entire sphere, relative to probability volume. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.GlobalHeat

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge Spectral
open scoped FlagAreas.Normal
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}


open Spherical
open FlagAreas.Normal (haar)
open Matrix
variable {r : Fin n} {V W : Frame n}

open Classical in
def kernel (b t : ℝ) (z w : Row n) :=
  if h : ∃ V : Frame n, rotate V z ∈ regularSphere n ∧ rotate V w ∈ regularSphere n then
    Surface.kernel b t (rotate h.choose z) (rotate h.choose w)
  else 0

theorem local_pos (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hz : z ∈ regularSphere n) (hw : w ∈ regularSphere n) :
    0 < Surface.kernel b t z w := Positive.heat_pos hn hb ht hz hw _

theorem formula (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hz : OnSphere z) (hw : OnSphere w)
    (hvz : rotate V z ∈ regularSphere n) (hv : rotate V w ∈ regularSphere n) :
    kernel b t z w = Surface.kernel b t (rotate V z) (rotate V w) := by
  have H := pair (by omega) hz hw
  rw [kernel,dite_eq_left H]
  obtain ⟨ha,hc⟩ := H.choose_spec
  have he := congrArg ENNReal.toReal (agree hn hb ht hz hw ha hc hvz hv)
  rwa [Doob.density,Doob.density,ENNReal.toReal_ofReal (local_pos hn hb ht ha hc).le,
    ENNReal.toReal_ofReal (local_pos hn hb ht hvz hv).le] at he

theorem regular_formula (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hz : z ∈ regularSphere n) (hw : w ∈ regularSphere n) :
    kernel b t z w = Surface.kernel b t z w := by
  simpa only [rotate_one] using formula hn hb ht (V := 1) (z := z) (w := w) hz.2 hw.2
    (by simpa only [rotate_one]) (by simpa only [rotate_one])

theorem positive (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hz : OnSphere z) (hw : OnSphere w) :
    0 < kernel b t z w := by
  obtain ⟨V,hv,hu⟩ := pair (by omega) hz hw
  rw [formula hn hb ht hz hw hv hu]
  exact local_pos hn hb ht hv hu

theorem invariant (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hz : OnSphere z) (hw : OnSphere w) (W : Frame n) :
    kernel b t (rotate W z) (rotate W w) = kernel b t z w := by
  have ha := on_rotate (by omega) W hz
  have hc := on_rotate (by omega) W hw
  obtain ⟨V,hv,hu⟩ := pair (by omega) ha hc
  rw [formula hn hb ht ha hc hv hu]
  rw [rotate_mul] at hv hu
  rw [rotate_mul,rotate_mul,formula hn hb ht hz hw hv hu]

theorem symmetric (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hz : OnSphere z) (hw : OnSphere w) : kernel b t w z = kernel b t z w := by
  obtain ⟨V,hv,hu⟩ := pair (by omega) hz hw
  rw [formula hn hb ht hz hw hv hu,formula hn hb ht hw hz hu hv]
  have he := congrArg ENNReal.toReal (Doob.symmetric hn hb ht hv hu)
  rwa [Doob.density,Doob.density,ENNReal.toReal_ofReal (local_pos hn hb ht hu hv).le,
    ENNReal.toReal_ofReal (local_pos hn hb ht hv hu).le] at he


theorem continuous (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) :
    ContinuousOn (Function.uncurry (kernel (n := n) b t)) (sphereSet n ×ˢ sphereSet n) := by
  rintro ⟨z,w⟩ ⟨hz,hw⟩
  obtain ⟨V,hv,hu⟩ := pair (by omega) (z := z) (w := w) hz hw
  let l := 𝓝[sphereSet n ×ˢ sphereSet n] (z,w)
  let f (p : Row n × Row n) := (rotate V p.1,rotate V p.2)
  have he : ∀ᶠ p in l, f p ∈ regularSphere n ×ˢ regularSphere n := by
    unfold l
    rw [nhdsWithin_prod_eq]
    exact prod_mem_prod (regular_near (by omega) hv) (regular_near (by omega) hu)
  have hc : Continuous f :=
    ((rotate_cont V).comp continuous_fst).prodMk ((rotate_cont V).comp continuous_snd)
  have L : Tendsto f l (𝓝[regularSphere n ×ˢ regularSphere n] (rotate V z,rotate V w)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.continuousWithinAt,he⟩
  have H := (local_cont hn hb ht _ ⟨hv,hu⟩).tendsto.comp L
  change Tendsto _ l (𝓝 (kernel b t z w))
  rw [formula hn hb ht hz hw hv hu]
  apply H.congr'
  filter_upwards [he,show ∀ᶠ p in l, p ∈ sphereSet n ×ˢ sphereSet n from self_mem_nhdsWithin]
    with p hp hs
  exact (formula hn hb ht hs.1 hs.2 hp.1 hp.2).symm


theorem measurable (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) :
    Measurable (Function.uncurry (kernel (n := n) b t)) := by
  classical
  have hm : MeasurableSet (sphereSet n) := sphere_compact.isClosed.measurableSet
  have he : Function.uncurry (kernel (n := n) b t) =
      (sphereSet n ×ˢ sphereSet n).piecewise (Function.uncurry (kernel b t)) (fun _ => 0) := by
    funext p
    by_cases h : p ∈ sphereSet n ×ˢ sphereSet n
    · exact (piecewise_eq_of_mem _ _ _ h).symm
    rw [piecewise_eq_of_notMem _ _ _ h]
    change kernel b t p.1 p.2 = 0
    rw [kernel,dite_eq_right]
    rintro ⟨V,hv,hu⟩
    have H (x : Row n) (hx : rotate V x ∈ regularSphere n) : OnSphere x := by
      simpa only [rotate_mul,inv_mul_cancel,rotate_one] using
        on_rotate (by omega) V⁻¹ (z := rotate V x) hx.2
    exact h ⟨H _ hv,H _ hu⟩
  rw [he]
  exact (continuous hn hb ht).measurable_piecewise continuous_const.continuousOn (hm.prod hm)

end FlagAreas.GlobalHeat
