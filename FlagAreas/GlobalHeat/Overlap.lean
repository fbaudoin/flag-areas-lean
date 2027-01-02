module

public import FlagAreas.GlobalHeat.Rotation
public import FlagAreas.GlobalHeat.Local

/-! Compatibility on overlaps of rotated charts. -/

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

def sphereSet (n : ℕ) := {z : Row n | OnSphere z}

theorem on_rotate (hn : 0 < n) (V : Frame n) (hz : OnSphere z) :
    OnSphere (rotate V z) := by
  let r : Fin n := ⟨0,hn⟩
  rw [← section_spec r hz,rotate_column]
  exact (project r _).property

theorem regular_near (hn : 0 < n) (hv : rotate V z ∈ regularSphere n) :
    ∀ᶠ u in 𝓝[sphereSet n] z, rotate V u ∈ regularSphere n := by
  have H : ∀ i, ∀ᶠ u in 𝓝[sphereSet n] z, rotate V u i ≠ 0 :=
    fun i => (((continuous_apply i).comp (rotate_cont V)).continuousWithinAt).eventually
      (eventually_ne_nhds (Doob.nonzero hv i))
  filter_upwards [eventually_all.mpr H,self_mem_nhdsWithin] with u hu hs
  exact ⟨fun i => pow_pos (norm_pos_iff.mpr (hu i)) _,on_rotate hn V hs⟩

theorem rotated_ae (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hz : OnSphere z)
    (hv : rotate V z ∈ regularSphere n) (hw : rotate W z ∈ regularSphere n) :
    Doob.density b t (rotate V z) ∘ rotate V =ᵐ[normalized n]
      Doob.density b t (rotate W z) ∘ rotate W := by
  let r : Fin n := ⟨0,by omega⟩
  have := Doob.normalized_prob r.pos
  have hm (A : Frame n) : Measurable (Doob.density b t (rotate A z) ∘ rotate A) :=
    (Doob.density_meas r.pos b t).of_uncurry_left.comp (rotate_cont A).measurable
  apply (withDensity_eq_iff_of_sigmaFinite (hm V).aemeasurable (hm W).aemeasurable).mp
  obtain ⟨Q,U,q⟩ := driver r b
  rw [← section_spec r hz] at hv hw ⊢
  exact (rotated_start hn hb ht q r _ hv).symm.trans (rotated_start hn hb ht q r _ hw)

theorem seq_cont {f : Row n → Row n → ℝ} {a d : Row n} {g : Row n → Row n}
    (H : ContinuousWithinAt (Function.uncurry f) (regularSphere n ×ˢ regularSphere n) (a,d))
    (L : Tendsto (fun u => (a,g u)) (𝓝[sphereSet n] w)
      (𝓝[regularSphere n ×ˢ regularSphere n] (a,d))) (hd : g w = d := by rfl) :
    ContinuousWithinAt ((fun y => ENNReal.ofReal (f a y)) ∘ g) (sphereSet n) w := by
  subst d
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (H.tendsto.comp L)

theorem fixed_cont (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t)
    (hv : rotate V z ∈ regularSphere n) (hw : rotate V w ∈ regularSphere n) :
    ContinuousWithinAt (Doob.density b t (rotate V z) ∘ rotate V) (sphereSet n) w := by
  have H := local_cont hn hb ht (rotate V z,rotate V w) ⟨hv,hw⟩
  have L : Tendsto (fun u => (rotate V z,rotate V u)) (𝓝[sphereSet n] w)
      (𝓝[regularSphere n ×ˢ regularSphere n] (rotate V z,rotate V w)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk (rotate_cont V)).continuousWithinAt,
      (regular_near (by omega) hw).mono fun _ h => ⟨hv,h⟩⟩
  exact seq_cont H L


theorem agree (hn : 2 ≤ n) (hb : b ≠ 0) (ht : 0 < t) (hz : OnSphere z) (hw : OnSphere w)
    (hvz : rotate V z ∈ regularSphere n) (hv : rotate V w ∈ regularSphere n)
    (hwz : rotate W z ∈ regularSphere n) (hu : rotate W w ∈ regularSphere n) :
    Doob.density b t (rotate V z) (rotate V w) =
      Doob.density b t (rotate W z) (rotate W w) := by
  by_contra h
  have H := (fixed_cont hn hb ht hvz hv).tendsto.prodMk_nhds (fixed_cont hn hb ht hwz hu).tendsto
  have he := H.eventually (isClosed_diagonal.isOpen_compl.mem_nhds
    (show (Doob.density b t (rotate V z) (rotate V w), Doob.density b t (rotate W z) (rotate W w)) ∈ (Set.diagonal ℝ≥0∞)ᶜ from h))
  obtain ⟨O,ho,hwO,hO⟩ := mem_nhdsWithin.mp he
  have hpos := volume_open (by omega) hw ho hwO
  have hs := (rotated_ae hn hb ht hz hvz hwz).and (Doob.regular_volume (by omega))
  obtain ⟨x,hxO,hx⟩ := (((frequently_ae_iff (p := fun u => u ∈ O)).mpr hpos.ne').and_eventually hs).exists
  exact hO ⟨hxO,hx.2.2⟩ hx.1

end FlagAreas.GlobalHeat
