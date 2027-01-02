module

public import FlagAreas.Return.Density
public import FlagAreas.Return.Average

/-! Conditional history probabilities converge to their pinned values on each proper prefix. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Return

open UnitAddTorus Period Loop Pinned
open Surface (regularSphere position normalized)
variable {n : ℕ} {b t s : ℝ} {z : Row n} {R : Measure (Pinned.Path n)}

open Bridge Spectral
open scoped FlagAreas.Normal
open Surface (vector polar phase)
variable {w y : Row n} {μ : Measure (Coord n)}


variable {A : Set (Pinned.Path n)} {E : Set (ℝ≥0 → Row n)} {D : Set (Row n)}
    [IsProbabilityMeasure R]
open Doob (Past history observed)


variable {ι : Type*} {l : Filter ι} {B : ι → Set (Row n)}

theorem start (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (ht : 0 < t) (hz : z ∈ regularSphere n) :
    numerator b t 0 R univ z = Doob.density b t z z := by
  rw [num_eq hn hb p ht hz,Measure.restrict_univ,sub_zero]
  have H : (fun γ => Doob.density b t (position 0 γ) z) =ᵐ[R] fun _ => Doob.density b t z z :=
    p.good.mono fun γ h => congrArg (fun w => Doob.density b t w z) (congrArg Prod.fst h.1)
  rw [lintegral_congr_ae H,lintegral_const,measure_univ,mul_one]

theorem scaled (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (hs : 0 ≤ s) (hst : s < t)
    (ha : Past s A) (h : Shrinks l B z) (hf : numerator b t s R A z ≠ ∞) :
    Tendsto (fun i => R.real (position t ⁻¹' B i ∩ A) / (normalized n).real (B i)) l
      (𝓝 (numerator b t s R A z).toReal) := by
  have H := density hn hb p hs hst ha
  have hi : ∫⁻ w, numerator b t s R A w ∂normalized n ≠ ∞ := by
    rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,← H]
    exact measure_ne_top _ _
  refine (average (by omega) h (num_meas hn hb hst A)
    (num_cont hn hb p hst A z hz.2) hf hi).congr' ?_
  filter_upwards with i
  rw [← withDensity_apply _ (h.meas i),← H,Measure.map_apply (Doob.pos_meas t) (h.meas i),
    Measure.restrict_apply (Doob.pos_meas t (h.meas i))]
  rfl

theorem denominator (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (ht : 0 < t) (h : Shrinks l B z) :
    Tendsto (fun i => R.real (position t ⁻¹' B i) / (normalized n).real (B i)) l
      (𝓝 (Doob.density b t z z).toReal) := by
  have ha : Past 0 (univ : Set (Pinned.Path n)) := ⟨univ,MeasurableSet.univ,rfl⟩
  have H := start hn hb p ht hz
  have hf : numerator b t 0 R univ z ≠ ∞ := by rw [H];exact ENNReal.ofReal_ne_top
  simpa only [inter_univ,H] using scaled hn hb p hz le_rfl ht ha h hf

theorem history_limit [IsFiniteMeasure μ] (ref : Reference μ)
    (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (hs : 0 ≤ s) (hst : s < t)
    (hE : MeasurableSet E) (h : Shrinks l B z) :
    Tendsto (fun i => R.real (position t ⁻¹' B i ∩ history s ⁻¹' E) /
      R.real (position t ⁻¹' B i)) l
      (𝓝 ((bridge μ b t z R).real (observed (t/2) s ⁻¹' E))) := by
  have ht := hs.trans_lt hst
  have H := Doob.history_formula ref hn hb p hz hs hst hE
  rw [← num_eq hn hb p hst hz] at H
  have hp := Doob.density_pos hn hb ht hz hz
  have hd : Doob.density b t z z ≠ ∞ := ENNReal.ofReal_ne_top
  have := (p.loop_law ref hn hb hz.2 (Doob.nonzero hz) ht).probability
  have hf : numerator b t s R (history s ⁻¹' E) z ≠ ∞ := by
    intro he
    rw [he,ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hd)] at H
    exact measure_ne_top _ _ H
  have hl := scaled hn hb p hz hs hst ⟨E,hE,rfl⟩ h hf
  have hd' := ENNReal.toReal_pos hp.ne' hd
  rw [Measure.real,H,ENNReal.toReal_mul,ENNReal.toReal_inv,mul_comm,← div_eq_mul_inv]
  refine (hl.div (denominator hn hb p hz ht h) hd'.ne').congr' ?_
  have := Doob.normalized_prob (n := n) (by omega)
  filter_upwards [h.pos] with i hi
  exact div_div_div_cancel_right₀ (ENNReal.toReal_pos hi.ne' (measure_ne_top _ _)).ne' _ _


theorem eventual_return (hn : 2 ≤ n) (hb : b ≠ 0) (p : Source b z R)
    (hz : z ∈ regularSphere n) (ht : 0 < t) (h : Shrinks l B z) :
    ∀ᶠ i in l, R (position t ⁻¹' B i) ≠ 0 := by
  have hd := ENNReal.toReal_pos (Doob.density_pos hn hb ht hz hz).ne' ENNReal.ofReal_ne_top
  filter_upwards [(denominator hn hb p hz ht h).eventually (lt_mem_nhds hd)] with i hi
  intro he
  simp [Measure.real,he] at hi

theorem balls (hn : 0 < n) (hz : OnSphere z) :
    Shrinks (𝓝[>] (0:ℝ)) (Metric.ball z) z := by
  refine ⟨fun _ => measurableSet_ball,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Spherical.volume_open hn hz Metric.isOpen_ball (Metric.mem_ball_self hε)
  intro δ hd
  filter_upwards [Ioo_mem_nhdsGT hd] with ε hε
  exact Metric.ball_subset_ball hε.2.le

end FlagAreas.Return
