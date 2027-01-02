module

public import FlagAreas.SkewProduct.Universal
public import FlagAreas.Area.Prescribed
public import FlagAreas.Immersion.Gaussian

/-! Replacing auxiliary product-space noises by given independent Brownian paths. -/

open Filter Topology MeasureTheory Set ProbabilityTheory FlagAreas.Geometry FlagAreas.Berger
open scoped NNReal Matrix.Norms.Operator FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.SkewProduct

variable {Ω Γ S E F : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    [MeasurableSpace S] [MeasurableSpace E] [MeasurableSpace F]
    {P : Measure Ω} {Q : Measure Γ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem replace_input {X : Ω → S} {A : Ω → E} {B : Γ → E}
    (hx : Measurable X) (ha : Measurable A) (hb : Measurable B)
    (hi : IndepFun X A P) (he : P.map A = Q.map B) {g : S × E → F} (hg : Measurable g) :
    P.map (fun x => g (X x,A x)) = (P.prod Q).map (fun z => g (X z.1,B z.2)) := by
  change P.map (g ∘ fun x => (X x,A x)) = (P.prod Q).map (g ∘ Prod.map X B)
  rw [← Measure.map_map hg (hx.prodMk ha),hi.map_prod_eq_prod_map_map hx.aemeasurable ha.aemeasurable,
    he,Measure.map_prod_map _ _ hx hb,Measure.map_map hg (hx.prodMap hb)]

def realPath (B : ℝ≥0 → Ω → ℝ) (x : Ω) : Noise := fun t => B t x

theorem realPath_meas {A : ℝ≥0 → Ω → ℝ} (ha : ∀ t, Measurable (A t)) :
    Measurable (realPath A) := Measurable.of_eval ha

omit [IsProbabilityMeasure P] in
theorem brownian_projective {A : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal A P)
    (ha : ∀ t, Measurable (A t)) :
    IsProjectiveLimit (P.map (realPath A)) BrownianReal.projectiveFamily := by
  intro I
  rw [Measure.map_map (by fun_prop) (realPath_meas ha)]
  exact (h.hasLaw I).map_eq

variable {n : ℕ}

def inputPaths (B : Fin n → ℝ≥0 → Ω → ℝ) (x : Ω) : Inputs n :=
  fun i => realPath (B i) x

theorem inputPaths_meas {B : Fin n → ℝ≥0 → Ω → ℝ} (hm : ∀ i t, Measurable (B i t)) :
    Measurable (inputPaths B) := Measurable.of_eval fun i => realPath_meas (hm i)

omit [IsProbabilityMeasure P] in
theorem inputPaths_law {A : Fin n → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Noise → ℝ}
    (h : ∀ i, IsBrownianReal (A i) P) (ha : ∀ i t, Measurable (A i t))
    (hi : iIndepFun (fun i => realPath (A i)) P)
    (g : IsBrownianReal B wiener) (hb : ∀ t, Measurable (B t)) :
    P.map (inputPaths A) = (copies n wiener).map (fun x i => realPath B (x i)) := by
  have H (i : Fin n) := (brownian_projective (h i) (ha i)).unique (brownian_projective g hb)
  unfold inputPaths copies
  rw [hi.map_fun_eq_pi_map (fun i => (realPath_meas (ha i)).aemeasurable),
    Measure.pi_map_pi (f := fun _ : Fin n => realPath B)
      (fun _ => (realPath_meas hb).aemeasurable)]
  simp_rw [H]

open PathArea Area

variable {r : Fin n} {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → FullFlag n}
    {A : ℝ → Ω → State n} {Z : ℝ → Ω → Row n}

def withColumns (r : Fin n) (X : ℝ → Ω → FullFlag n) (A : ℝ → Ω → State n)
    (β : Fin n → ℝ≥0 → Ω → ℝ) (x : Ω) (t : ℝ≥0) : Coord n × State n :=
  ((X t x).weights r, WithLp.toLp 2 fun j => A t x j + Real.sqrt 2 * β j t x)

def withCommon (Z : ℝ → Ω → Row n) (B : ℝ≥0 → Ω → ℝ) (x : Ω) (t : ℝ≥0) :
    Coord n × State n :=
  (massPath Z t x, WithLp.toLp 2 fun j => wind Z t x j + B t x)

def readColumns (a : Selection n) (r : Fin n) (z : Paths n × Inputs n) (t : ℝ≥0) :
    Coord n × State n :=
  ((z.1 t).weights r, WithLp.toLp 2 fun j => area a r t z.1 j + Real.sqrt 2 * z.2 j t)

theorem readColumns_meas (a : Selection n) (r : Fin n) : Measurable (readColumns a r) := by
  apply Measurable.of_eval
  intro t
  refine ((Normal.pivot_cont r).measurable.comp
    ((measurable_pi_apply t).comp measurable_fst)).prodMk ?_
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp
  apply Measurable.of_eval
  intro j
  exact ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable.comp
    ((area_meas a r t).comp measurable_fst)).add (measurable_const.mul
      ((measurable_pi_apply t).comp ((measurable_pi_apply j).comp measurable_snd)))

def readCommon (z : (ℝ≥0 → Row n) × Noise) (t : ℝ≥0) : Coord n × State n :=
  ((polarRead z.1 t).1, WithLp.toLp 2 fun j => (polarRead z.1 t).2 j + z.2 t)

theorem readCommon_meas : Measurable (readCommon (n := n)) := by
  apply Measurable.of_eval
  intro t
  have H := ((measurable_pi_apply t).comp (polarRead_meas (n := n))).comp
    (show Measurable (Prod.fst : (ℝ≥0 → Row n) × Noise → _) from measurable_fst)
  refine H.fst.prodMk ?_
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp
  apply Measurable.of_eval
  intro j
  exact ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable.comp H.snd).add
    ((measurable_pi_apply t).comp measurable_snd)

theorem independent_columns (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r)
    (hs : IsArea P r (flagCoordinates X r) A)
    (hc : ∀ᵐ x ∂P, ContinuousOn (fun s => A s x) (Ici 0))
    {β : Fin n → ℝ≥0 → Ω → ℝ} (hβ : ∀ i, IsBrownianReal (β i) P)
    (hm : ∀ i t, Measurable (β i t)) (hind : iIndepFun (fun i => realPath (β i)) P)
    (hx : IndepFun (Affine.flags X) (inputPaths β) P)
    {B : ℝ≥0 → Noise → ℝ} (h : IsBrownianReal B wiener) (hb : ∀ t, Measurable (B t)) :
    P.map (withColumns r X A β) = (P.prod (copies n wiener)).map (areaTrace r X A B) := by
  obtain ⟨a,q⟩ := Immersion.reconstruct hn p hi
  have he : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → A t x = area a r t (Affine.flags X x) :=
    ((q.identify p (p.random_affine hi) hs hc).and (q.wind_eq p)).mono
      fun _ e t ht => (e.1 t ht).trans (e.2 t ht)
  have mb : Measurable (fun x : Inputs n => fun i => realPath B (x i)) :=
    Measurable.of_eval fun i => (realPath_meas hb).comp (measurable_pi_apply i)
  have H := replace_input p.meas (inputPaths_meas hm) mb hx (inputPaths_law hβ hm hind h hb)
    (readColumns_meas a r)
  refine (Measure.map_congr ?_).trans (H.trans (Measure.map_congr ?_))
  · filter_upwards [he] with x e
    funext t
    simp only [withColumns,readColumns,e t t.val_nonneg]
    rfl
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with z e
    funext t
    simp only [areaTrace,readColumns,e t t.val_nonneg]
    rfl

theorem independent_common (p : Diffusion 1 P ℱ Z)
    {D : ℝ≥0 → Ω → ℝ} (hd : IsBrownianReal D P) (hm : ∀ t, Measurable (D t))
    (hi : IndepFun (tracePath Z) (realPath D) P)
    {B : ℝ≥0 → Noise → ℝ} (h : IsBrownianReal B wiener) (hb : ∀ t, Measurable (B t)) :
    P.map (withCommon Z D) = (P.prod wiener).map (commonTrace Z B 1) := by
  have H := replace_input p.toMoments.trace_meas (realPath_meas hm) (realPath_meas hb) hi
    ((brownian_projective hd hm).unique (brownian_projective h hb)) readCommon_meas
  unfold readCommon at H
  simp only [polarRead,lift_trace] at H
  unfold commonTrace withCommon
  simp only [mul_one]
  exact H

variable {Δ : Type*} [l : MeasurableSpace Δ] {R : Measure Δ} [IsProbabilityMeasure R]
    {𝒢 : Filtration ℝ≥0 k} {ℋ : Filtration ℝ≥0 l} {Y : ℝ → Γ → Row n}
    {V : ℝ → Δ → Row n} {W : FullFlag n} {z : Row n}

/-- The two equalities on the whole time-indexed product space. Independence is
required from the flag and from the round sphere path, respectively. -/
theorem process_laws (hn : 2 ≤ n) (hne : ∀ j, z j ≠ 0) (hw : W.weights r = masses z)
    (p : Normal.Diffusion P ℱ X) (hi : ∀ᵐ x ∂P, X 0 x = W)
    (hc : ∀ᵐ x ∂P, ContinuousOn (fun s => A s x) (Ici 0))
    (hs : IsArea P r (flagCoordinates X r) A)
    (q : Diffusion (Real.sqrt 2) Q 𝒢 Y) (hj : ∀ᵐ y ∂Q, Y 0 y = z)
    (d : Diffusion 1 R ℋ V) (hk : ∀ᵐ y ∂R, V 0 y = z)
    {β : Fin n → ℝ≥0 → Ω → ℝ} (hβ : ∀ i, IsBrownianReal (β i) P)
    (hm : ∀ i t, Measurable (β i t)) (hind : iIndepFun (fun i => realPath (β i)) P)
    (hx : IndepFun (Affine.flags X) (inputPaths β) P)
    {D : ℝ≥0 → Δ → ℝ} (hd : IsBrownianReal D R) (hm' : ∀ t, Measurable (D t))
    (hiD : IndepFun (tracePath V) (realPath D) R) :
    P.map (withColumns r X A β) = Q.map (polarTrace Y) ∧
    Q.map (polarTrace Y) = R.map (withCommon V D) := by
  obtain ⟨B,h,hb,_⟩ := brownian_exists
  have he : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r := by
    filter_upwards [hi] with x e
    intro j
    rw [e,hw]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hne j))
  obtain ⟨h1,h2⟩ := universal hn hne hw p hi hc (hs.all_sums hn p he) q hj d hk h hb
  exact ⟨(independent_columns hn p he hs hc hβ hm hind hx h hb).trans h1,
    h2.trans (independent_common d hd hm' hiD h hb).symm⟩

end FlagAreas.SkewProduct
