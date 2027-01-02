module

public import FlagAreas.SkewProduct.RowLaw

/-! The representation with only the initial masses specified. -/

open Filter Topology MeasureTheory Set ProbabilityTheory FlagAreas.Geometry FlagAreas.Berger
open scoped NNReal Matrix.Norms.Operator FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.SkewProduct

open Area Construction

variable {n : ℕ} {r : Fin n} {Ω Γ Δ : Type*}
    [m : MeasurableSpace Ω] [k : MeasurableSpace Γ] [l : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Γ} {R : Measure Δ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {ℱ : Filtration ℝ≥0 m} {𝒢 : Filtration ℝ≥0 k} {ℋ : Filtration ℝ≥0 l}
    {X : ℝ → Ω → FullFlag n} {A : ℝ → Ω → State n} {z : Row n}
    {Y : ℝ → Γ → Row n} {V : ℝ → Δ → Row n}

abbrev Pairs (n : ℕ) := ℝ≥0 → Coord n × State n

omit [IsProbabilityMeasure P] in
theorem pair_meas (p : Normal.Diffusion P ℱ X) (r : Fin n)
    (hm : ∀ t : ℝ≥0, Measurable (A t)) : Measurable (pairPath r X A) :=
  Measurable.of_eval fun t =>
    ((Normal.pivot_cont r).measurable.comp (p.observed t.2)).prodMk (hm t)

variable {B : ℝ≥0 → Noise → ℝ}

def addNoise (B : ℝ≥0 → Noise → ℝ) (u : Pairs n × Inputs n) (t : ℝ≥0) :
    Coord n × State n :=
  ((u.1 t).1,WithLp.toLp 2 fun j => (u.1 t).2 j + Real.sqrt 2 * B t (u.2 j))

theorem addNoise_meas (hb : ∀ t, Measurable (B t)) : Measurable (addNoise (n := n) B) := by
  apply Measurable.of_eval
  intro t
  have H := (measurable_pi_apply t).comp
    (show Measurable (Prod.fst : Pairs n × Inputs n → _) from measurable_fst)
  refine H.fst.prodMk ?_
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp
  apply Measurable.of_eval
  intro j
  exact ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable.comp H.snd).add
    (measurable_const.mul ((hb t).comp ((measurable_pi_apply j).comp measurable_snd)))

omit [IsProbabilityMeasure P] in
theorem addNoise_law {Z : Ω → Pairs n} (hz : Measurable Z) (hb : ∀ t, Measurable (B t)) :
    ((P.map Z).prod (copies n wiener)).map (addNoise B) =
      (P.prod (copies n wiener)).map (fun u => addNoise B (Z u.1,u.2)) := by
  have H := Measure.map_prod_map P (copies n wiener) hz measurable_id
  rw [Measure.map_id] at H
  rw [H,Measure.map_map (addNoise_meas hb) (hz.prodMap measurable_id)]
  rfl

omit [IsProbabilityMeasure P] in
theorem interior_of_masses {x : Coord n} (hpos : ∀ j, 0 < x j)
    (hx : ∀ᵐ ω ∂P, (X 0 ω).weights r = x) : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r := by
  filter_upwards [hx] with ω e
  intro j
  rw [e]
  exact hpos j

theorem columns (hn : 2 ≤ n) (hne : ∀ j, z j ≠ 0)
    (p : Normal.Diffusion P ℱ X) (hx : ∀ᵐ ω ∂P, (X 0 ω).weights r = masses z)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun s => A s ω) (Ici 0))
    (hs : IsArea P r (flagCoordinates X r) A)
    (q : Diffusion (Real.sqrt 2) Q 𝒢 Y) (hj : ∀ᵐ y ∂Q, Y 0 y = z)
    (d : Diffusion 1 R ℋ V) (hk : ∀ᵐ y ∂R, V 0 y = z)
    (h : IsBrownianReal B wiener) (hb : ∀ t, Measurable (B t)) :
    (P.prod (copies n wiener)).map (areaTrace r X A B) = Q.map (polarTrace Y) := by
  have hi := interior_of_masses (fun j => sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hne j))) hx
  obtain ⟨a,hm,_,ca,sa,_⟩ := Mixture.area_limit hn P.toProbabilityMeasure (p.random_affine hi)
  have c := ca.mono fun _ e => e.continuousOn (s := Ici 0)
  have he := Immersion.indistinguishable hs sa.left hc c
  obtain ⟨S,𝒮,T,W,hw,hw',u,hu,ht,H⟩ := reference_row hn p hi hx sa.left c
  have g := Normal.project u hu (.inr rfl)
  have h0 : ∀ᵐ ω ∂(S : Measure _), projection T 0 ω = flag W :=
    ht.mono fun _ e => congrArg flag e
  have hc' := (u.lift (hu.nonexit (fun M => horizontal_data M r) hn hw u.paths ht)).paths.mono
    fun _ e => e.2
  have h' := (horizontal_partition_limit hn hw S u ht hu).1
  have K := (universal hn hne ((flag_weights W r).trans hw') g h0 hc' h' q hj d hk h hb).1
  have mt : Measurable (polarTrace (rowPath T r)) := by
    rw [polar_eq]
    exact polarRead_meas.comp (row_meas u r)
  have L := congrArg (fun ν : Measure (Pairs n) => (ν.prod (copies n wiener)).map (addNoise B)) H
  rw [addNoise_law (pair_meas p r (fun t => hm t)) hb,addNoise_law mt hb] at L
  refine (Measure.map_congr ?_).trans (L.trans ((Measure.map_congr ?_).trans K))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with w e
    funext t
    simp only [areaTrace,addNoise,pairPath,e t t.2]
  · filter_upwards with w
    funext t
    simp only [addNoise,polarTrace,areaTrace,projection,flag_weights]
    rfl

/-- The initial flag may have an arbitrary distribution supported on the
given mass level set. Only independence of the noises from their respective
underlying paths is required. -/
theorem mass_process_laws (hn : 2 ≤ n) (hne : ∀ j, z j ≠ 0)
    (p : Normal.Diffusion P ℱ X) (hx0 : ∀ᵐ x ∂P, (X 0 x).weights r = masses z)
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
  have he := interior_of_masses (fun j => sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hne j))) hx0
  refine ⟨(independent_columns hn p he hs hc hβ hm hind hx h hb).trans
    (columns hn hne p hx0 hc hs q hj d hk h hb),?_⟩
  rw [independent_common d hd hm' hiD h hb]
  symm
  apply common_law d q h hb _ _ (sphere_nonexit hn d hk hne)
  · rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  · rw [Measure.map_congr (show V 0 =ᵐ[R] fun _ => z from hk),
      Measure.map_congr (show Y 0 =ᵐ[Q] fun _ => z from hj)]
    simp

end FlagAreas.SkewProduct
