module

public import FlagAreas.SkewProduct.Masses
public import FlagAreas.StrongAngle.Condition
public import FlagAreas.TwoPoint.Display

/-! Section 4.3 for a random starting flag with prescribed masses. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Endpoint FlagAreas.Dirichlet
open scoped NNReal Matrix.Norms.Operator FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.TwoPoint

open SkewProduct Area Berger

variable {n : ℕ} {Ω Γ : Type*} [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 m} {r : Fin n} {X : ℝ → Ω → FullFlag n}
    {A : ℝ → Ω → State n} {x : Coord n} {t : ℝ}

theorem transfer_version {Z : Ω → Pairs n} {Y : Γ → Pairs n}
    (hz : Measurable Z) (hy : Measurable Y) (he : Q.map Y = P.map Z)
    (s : ℝ≥0) (u : Coord n) {f : Coord n → ℂ} (hf : Measurable f)
    (h : P[fun ω => phase u (Z ω s).2 | given (fun ω => (Z ω s).1)] =ᵐ[P]
      fun ω => f (Z ω s).1) :
    Q[fun ω => phase u (Y ω s).2 | given (fun ω => (Y ω s).1)] =ᵐ[Q]
      fun ω => f (Y ω s).1 := by
  have H : Measurable (fun z : Pairs n => phase u (z s).2) :=
    (show Measurable (phase u) by unfold phase; fun_prop).comp (measurable_pi_apply s).snd
  refine StrongAngle.condition_law (r := fun z : Pairs n => (z s).1) hz hy he H (measurable_pi_apply s).fst hf ?_ h
  exact (integrable_const (1:ℝ)).mono' (H.comp hz).aestronglyMeasurable
    (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

/-- Equivalence, for every measurable candidate, to a conditional expectation
on a reference space where the entire initial matrix is fixed. -/
theorem reference_version (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ ω ∂P, X 0 ω ∈ Normal.interior r)
    (hx : ∀ᵐ ω ∂P, (X 0 ω).weights r = x)
    (hs : IsArea P r (flagCoordinates X r) A) (ht : 0 < t) (u : Coord n) :
    ∃ (R : Law n) (Y : ℝ → Construction.Sample n → Coord n)
      (D : ℝ → Construction.Sample n → State n),
      ConditionalArea R x Y D ∧ Measurable (Y t) ∧
      ∀ f : Coord n → ℂ, Measurable f →
        ((P[fun ω => phase u (A t ω) | given (flagWeights X r t)] =ᵐ[P]
          fun ω => f (flagWeights X r t ω)) ↔
         ((R : Measure _)[fun ω => phase u (D t ω) | given (Y t)] =ᵐ[(R : Measure _)]
          fun ω => f (Y t ω))) := by
  obtain ⟨a,hm,_,ca,sa,_⟩ := Mixture.area_limit hn P.toProbabilityMeasure (p.random_affine hi)
  obtain ⟨R,𝒮,T,W,hw,hw',q,hq,h0,H⟩ := reference_row hn p hi hx sa.left
    (ca.mono fun _ e => e.continuousOn)
  have hc := horizontal_conditional hn hw R q h0 hq
    (horizontal_partition_limit hn hw R q h0 hq).1.left
  have e : flagWeights (projection T) r = massPath (rowPath T r) := by
    funext s ω
    rw [flagWeights,projection,flag_weights]
    rfl
  rw [hw',e] at hc
  refine ⟨R,_,_,hc,masses_meas q r ht.le,?_⟩
  intro f hf
  have hm' : Measurable (polarTrace (rowPath T r)) := by
    rw [polar_eq]
    exact polarRead_meas.comp (row_meas q r)
  have hM := pair_meas p r (A := Affine.functional a r X) (fun s => hm s)
  have E := condExp_congr_ae (m := given (flagWeights X r t))
    ((hs.unique sa.left ht.le).mono fun _ e => congrArg (phase u) e)
  constructor
  · intro h
    exact transfer_version hM hm' H.symm ⟨t,ht.le⟩ u hf (E.symm.trans h)
  · intro h
    exact E.trans (transfer_version hm' hM H ⟨t,ht.le⟩ u hf h)

/-- For any starting flag with these initial masses, uniform left sums suffice
to identify the continuous interior version at all positive times. -/
theorem mass_transform {r : Fin (n+1)} {X : ℝ → Ω → FullFlag (n+1)}
    {A : ℝ → Ω → State (n+1)} {x : Coord (n+1)}
    (hn : 0 < n) (p : Normal.Diffusion P ℱ X)
    (hx : inside x) (hi : ∀ᵐ ω ∂P, (X 0 ω).weights r = x)
    (hs : IsArea P r (flagCoordinates X r) A) (ht : 0 < t) (u : Coord (n+1)) :
    let Y := flagWeights X r t
    let version := fun f : Coord (n+1) → ℂ => Measurable f ∧
      ContinuousOn f {y | inside y} ∧
      (P[fun ω => phase u (A t ω) | given Y] =ᵐ[P] fun ω => f (Y ω))
    (∃ f, version f) ∧ ∀ f, version f → ∀ y, inside y → f y = ↑(display u x y t) := by
  have hn' : 2 ≤ n+1 := by omega
  obtain ⟨R,Y,D,h,hm,e⟩ := reference_version hn' p (interior_of_masses hx.1 hi) hi hs ht u
  have hy : ∀ᵐ ω ∂(R : Measure _), inside (Y t ω) :=
    (ae_map_iff hm.aemeasurable inside_meas).mp (law_inside h.1 (by omega) hx.simplex ht)
  have hv : Measurable (fun z => value u t (x,z)) :=
    (value_meas hn' u ht).comp (measurable_const.prodMk measurable_id)
  refine ⟨⟨_,hv,value_continuous hn' hx ht u,(e _ hv).mpr (fixed hn' hx h ht hy u)⟩,?_⟩
  intro f hf y hY
  exact (unique_version hn' hx ht h hm hf.1 hf.2.1 ((e f hf.1).mp hf.2.2) hY).trans
    ((value_eq u t hx hY).symm.trans (value_display hn hx hY ht u))

end FlagAreas.TwoPoint
