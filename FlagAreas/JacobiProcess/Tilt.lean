module

public import FlagAreas.JacobiProcess.Window

/-! Identification of the entire tilted radial path up to a finite horizon. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}


open scoped NNReal
open FlagAreas.Uniqueness
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m} {Y : ℝ → Ω → Coord (n+1)} {v : Coord (n+1)}
  {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
  {𝒢 : Filtration ℝ≥0 k} {Z : ℝ → Γ → Coord (n+1)}
  {μ : Measure (Coord (n+1))} {T : ℝ≥0}
open FlagAreas.Gaussian
variable {B : Cov (n+1)} {X : ℝ → Γ → Point n} {z : Point n}

theorem tilted_window (p : Change.Model P ℱ Y B v x) (ref : Reference μ)
    (hn : 2 ≤ n+1) (T : ℝ≥0) :
    Window (Change.tilted P B v x Y T) ℱ Y μ v x T := by
  refine ⟨(p.equivalent T.val_nonneg).1.ae_le p.start,fun a => ?_,fun a _ =>
    (p.interior a.val_nonneg T.val_nonneg).mono fun _ h => h.simplex,?_⟩
  · have H := p.radial a a.val_nonneg
    rw [Real.toNNReal_coe] at H
    exact H
  intro a b hab hb E hE l
  exact p.conditional_moments ref hn (s := (a:ℝ)) a.val_nonneg
    (by rw [Real.toNNReal_coe];exact hE) hab hb l

def twice (𝒢 : Filtration ℝ≥0 k) : Filtration ℝ≥0 k where
  seq t := 𝒢 (2*t)
  mono' _ _ h := 𝒢.mono (mul_le_mul_of_nonneg_left h (by positivity))
  le' _ := 𝒢.le _

def sped (X : ℝ → Γ → Point n) (t : ℝ) (ω : Γ) := (X (2*t) ω).val

theorem kernel_flow (ref : Reference μ) (v : Coord (n+1)) (z w : Point n)
    (l : Index (n+1)) (ht : 0 ≤ t) :
    ∫ y, (power l y.val : ℂ) ∂kernel (shapes v) z (2*t) w = Change.flow μ v w.val l t := by
  have hc : Continuous (fun w : Point n => (power l w.val : ℂ)) :=
    obs_cont (Poly.mon l le_rfl)
  rw [Change.flow_eq ref (radial_law v w.property) (Nat.succ_pos n) w.property ht]
  change (∫ y, (power l y.val : ℂ) ∂(transition (shapes v) (2*t) w.val).map (fixPoint z)) =
    ↑(∫ y, power l y ∂transition (shapes v) (2*t) w.val)
  rw [integral_map (fix_meas z).aemeasurable hc.aestronglyMeasurable,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [fix_ae (shapes v) z w (2*t)] with y hy
  rw [hy]

theorem Motion.window (q : Motion Q 𝒢 X (shapes v) z) (ref : Reference μ) (T : ℝ≥0) :
    Window Q (twice 𝒢) (sped X) μ v z.val T := by
  refine ⟨?_,?_,fun a _ => .of_forall fun ω => (X (2*a) ω).property,?_⟩
  · simpa only [sped,mul_zero] using q.start.mono fun ω h => congrArg Subtype.val h
  · intro a
    have H := q.adapted (2*a)
    rw [NNReal.coe_mul,NNReal.coe_ofNat] at H
    exact measurable_subtypeVal.comp H
  intro a b hab _ E hE l
  have h : (a:ℝ) ≤ b := hab
  have H := q.markov (2*a) (2*b) (by push_cast;linarith) E hE
  rw [NNReal.coe_mul,NNReal.coe_ofNat,← mul_sub] at H
  have hc : Continuous (fun w : Point n => (power l w.val : ℂ)) := obs_cont (Poly.mon l le_rfl)
  have hm : Measurable (fun w : Point n => Change.flow μ v w.val l (b-a)) :=
    (Change.flow_meas ref (Nat.succ_pos n) v l _).comp measurable_subtypeVal
  unfold sped Change.evolve
  rw [← integral_map (q.meas (by positivity : 0 ≤ 2*(b:ℝ))).aemeasurable hc.aestronglyMeasurable,
    H,Measure.snd,integral_map measurable_snd.aemeasurable hc.aestronglyMeasurable,
    Measure.integral_compProd]
  · simp only [kernel_flow ref v z _ l (sub_nonneg.mpr h)]
    rw [integral_map (q.meas (by positivity : 0 ≤ 2*(a:ℝ))).aemeasurable hm.aestronglyMeasurable]
  exact (hc.comp continuous_snd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem tilted_law (p : Change.Model P ℱ Y B v z.val) (hn : 2 ≤ n+1)
    (q : Motion Q 𝒢 X (shapes v) z) (T : ℝ≥0) :
    (Change.tilted P B v z.val Y T).map (clip T Y) = Q.map (clip T (sped X)) := by
  obtain ⟨μ,_,ref⟩ := reference_exists (Nat.succ_pos n)
  have : IsProbabilityMeasure (Change.tilted P B v z.val Y T) := p.probability T.val_nonneg
  exact (tilted_window p ref hn T).law (q.window ref T) ref

end FlagAreas.JacobiProcess
