module

public import FlagAreas.JacobiProcess.Projection
public import FlagAreas.JacobiProcess.Tilt

/-! Jacobi evolution at twice the speed with arbitrary initial distribution. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}


open FlagAreas.Construction
open scoped NNReal
open SimplexJacobi (raw raw_cont)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Point n} {z : Point n}
open SkewProduct (Regular eval)
open SimplexJacobi (generator raw_poly)
variable {v : Coord (n+1)}

structure Radial (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (X : ℝ → Ω → Point n)
    (u : Shape (n+1)) : Prop where
  adapted : ∀ a : ℝ≥0, Measurable[ℱ a] (X a)
  paths : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Ici 0)
  test : ∀ {d : ℕ} {f : Coord (n+1) → ℝ}, Poly d f →
    LocalTest P ℱ (eval X (obs f)) (eval X (obs (fun y => 2 * generator u f y)))

omit [IsProbabilityMeasure P] in
theorem Radial.regular (h : Radial P ℱ X u) : Regular P ℱ X :=
  ⟨fun _ hf a => hf.measurable.comp (h.adapted a),h.paths⟩

omit [IsProbabilityMeasure P] in
theorem Radial.meas (h : Radial P ℱ X u) (ht : 0 ≤ t) : Measurable (X t) :=
  (h.adapted ⟨t,ht⟩).mono (ℱ.le _) le_rfl

theorem Radial.mode (h : Radial P ℱ X u) {a : ℝ≥0} {A : Set Ω}
    (ha : MeasurableSet[ℱ a] A) (ht : (a:ℝ) ≤ t) (τ : Index n) :
    ∫ ω in A, raw u τ (X t ω).val ∂P =
      Real.exp (-SimplexJacobi.loss u (degree τ)*(2*(t-a))) * ∫ ω in A, raw u τ (X a ω).val ∂P := by
  let c := 2 * SimplexJacobi.loss u (degree τ)
  let M (r : ℝ) := ∫ ω in A, eval X (obs (raw u τ)) r ω ∂P
  let F (r : ℝ) := M r * ↑(Real.exp (c*r))
  have hf := raw_poly u τ
  have hc : ContinuousOn F (Ici (a:ℝ)) :=
    ((SkewProduct.mean_cont h.regular (obs_cont hf) A).mono (Ici_subset_Ici.mpr a.2)).mul
      (by fun_prop)
  have hd (r : ℝ) (hr : (a:ℝ) < r) : HasDerivAt F 0 r := by
    have H := Uniqueness.event_deriv (h.test hf) (bounded h.regular (obs_cont hf)
      (obs_cont ((SimplexJacobi.preserves u hf).scale 2))) (s := (a:ℝ)) a.val_nonneg (A := A) (by rw [Real.toNNReal_coe];exact ha) hr
    convert H.mul (((hasDerivAt_id' r).const_mul c).exp.ofReal_comp) using 1
    simp only [eval,obs,c,SimplexJacobi.raw_eigen u τ (X r _).property,
      integral_complex_ofReal,integral_const_mul]
    push_cast
    ring
  have H := Berger.zero_deriv hc hd ht
  simp only [F,M,eval,obs,integral_complex_ofReal,← Complex.ofReal_mul,Complex.ofReal_inj] at H
  apply mul_right_cancel₀ (Real.exp_ne_zero (c*t))
  rw [H]
  unfold c
  rw [mul_right_comm _ (∫ ω in A, raw u τ (X a ω).val ∂P),← Real.exp_add]
  ring_nf

theorem Radial.markov (h : Radial P ℱ X u) (z : Point n) {a : ℝ≥0}
    (ht : (a:ℝ) ≤ t) {A : Set Ω} (ha : MeasurableSet[ℱ a] A) :
    (P.restrict A).map (X t) =
      (((P.restrict A).map (X a)).compProd (kernel u z (2*(t-a)))).snd := by
  apply determine u
  intro τ
  have hc : Continuous (fun w : Point n => raw u τ w.val) := (raw_cont u τ).comp continuous_subtypeVal
  have hm (r : ℝ) (hr : 0 ≤ r) : Measurable (X r) :=
    (h.adapted ⟨r,hr⟩).mono (ℱ.le _) le_rfl
  rw [propagated u z _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr ht)),
    integral_map (hm t (a.2.trans ht)).aemeasurable hc.aestronglyMeasurable,
    integral_map (hm a a.2).aemeasurable hc.aestronglyMeasurable]
  exact h.mode ha ht τ

open FlagAreas.Geometry
open scoped FlagAreas.Normal Matrix.Norms.Operator

omit [IsProbabilityMeasure P] in
theorem flag_radial {W : ℝ → Ω → FullFlag (n+1)} (h : Normal.Diffusion P ℱ W)
    (r : Fin (n+1)) : Radial P ℱ (fun t ω => massPoint r (W t ω)) (shapes 0) :=
  ⟨fun a => (mass_cont r).measurable.comp (h.adapted a),
   h.paths.mono fun _ hw => (mass_cont r).comp_continuousOn hw,fun hf => flag_test h r hf⟩

theorem Radial.window (q : Radial P ℱ X (shapes v)) {μ : Measure (Coord (n+1))}
    (ref : Reference μ) (init : ∀ᵐ ω ∂P, X 0 ω = z) (T : ℝ≥0) :
    Window P ℱ (fun t ω => (X t ω).val) μ v z.val T := by
  refine ⟨init.mono (fun _ h => congrArg Subtype.val h),
    fun a => measurable_subtypeVal.comp (q.adapted a),
    fun a _ => .of_forall fun ω => (X a ω).property,?_⟩
  intro a b hab _ E hE l
  have h : (a:ℝ) ≤ b := hab
  have H := q.markov z h hE
  have hc : Continuous (fun w : Point n => (power l w.val : ℂ)) := obs_cont (Poly.mon l le_rfl)
  have hm : Measurable (fun w : Point n => Change.flow μ v w.val l (b-a)) :=
    (Change.flow_meas ref (Nat.succ_pos n) v l _).comp measurable_subtypeVal
  unfold Change.evolve
  rw [← integral_map (q.meas (t := (b:ℝ)) b.val_nonneg).aemeasurable hc.aestronglyMeasurable,
    H,Measure.snd,integral_map measurable_snd.aemeasurable hc.aestronglyMeasurable,
    Measure.integral_compProd]
  · simp only [kernel_flow ref v z _ l (sub_nonneg.mpr h)]
    rw [integral_map (q.meas (t := (a:ℝ)) a.val_nonneg).aemeasurable hm.aestronglyMeasurable]
  exact (hc.comp continuous_snd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {Γ : Type*} [k : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 k} {Y : ℝ → Γ → Point n}

theorem Radial.path_law (p : Radial P ℱ X (shapes v)) (init : ∀ᵐ ω ∂P, X 0 ω = z)
    (q : Motion Q 𝒢 Y (shapes v) z) (T : ℝ≥0) :
    P.map (clip T (fun t ω => (X t ω).val)) = Q.map (clip T (sped Y)) := by
  obtain ⟨μ,_,ref⟩ := reference_exists (Nat.succ_pos n)
  exact (p.window ref init T).law (q.window ref T) ref

theorem flag_path {W : ℝ → Ω → FullFlag (n+1)} (h : Normal.Diffusion P ℱ W)
    (r : Fin (n+1)) (hi : ∀ᵐ ω ∂P, (W 0 ω).weights r = z.val)
    (q : Motion Q 𝒢 Y (shapes 0) z) (T : ℝ≥0) :
    P.map (clip T (fun t ω => (W t ω).weights r)) = Q.map (clip T (sped Y)) :=
  (flag_radial h r).path_law (hi.mono fun _ he => Subtype.ext he) q T
theorem Radial.modes (p : Radial P ℱ X u) : ModeLaw P ℱ X u 2 :=
  ⟨by norm_num,fun h => p.meas h,p.paths,fun ha ht i => p.mode ha ht i⟩

theorem flag_stopping {W : ℝ → Ω → FullFlag (n+1)} (h : Normal.Diffusion P ℱ W)
    (r : Fin (n+1)) (z : Point n) {τ : Ω → ℝ≥0} {A : Set Ω}
    (hτ : Normal.Known ℱ τ univ) (ha : Normal.Known ℱ τ A) (ht : 0 ≤ t) :
    (P.restrict A).map (fun ω => massPoint r (W (τ ω+t) ω)) =
      (((P.restrict A).map (fun ω => massPoint r (W (τ ω) ω))).compProd
        (kernel (shapes 0) z (2*t))).snd :=
  (flag_radial h r).modes.strong_transition z hτ ha ht
end FlagAreas.JacobiProcess
