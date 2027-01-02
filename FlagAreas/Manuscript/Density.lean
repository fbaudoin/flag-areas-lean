module

public import FlagAreas.Manuscript.Loop
public import FlagAreas.Manuscript.Kernel
public import FlagAreas.Winding.Main

/-! The two densities used after the final lemma, including a weakly
continuous conditional distribution of the winding increment. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Geometry
open FlagAreas.Dirichlet FlagAreas.JacobiProcess FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Manuscript

open Surface (Sphere)
open BergerMetric (position ambientPath)

variable {n : ℕ} {b t : ℝ} {x y : Coord (n+1)}

def windingLaw (hn : 0 < n) (hb : 0 < b) (ht : 0 < t) (hx : inside x)
    (y : {y : Coord (n+1) // inside y}) : ProbabilityMeasure (State (n+1)) :=
  ⟨Bridge.measure b t x y.val,(Bridge.density_law (by omega) hx y.property ht hb.ne').1⟩

theorem windingLaw_cont (hn : 0 < n) (hb : 0 < b) (ht : 0 < t) (hx : inside x) :
    Continuous (windingLaw hn hb ht hx) := by
  refine continuous_iff_continuousAt.mpr fun y => tendsto_iff_seq_tendsto.mpr fun a ha => ?_
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  have he (z : {y : Coord (n+1) // inside y}) :
      charFun (windingLaw hn hb ht hx z) = Bridge.phi b t x z.val :=
    (Bridge.density_law (by omega) hx z.property ht hb.ne').2.1
  intro v
  simp only [Function.comp_apply,he]
  exact Bridge.phi_limit (by omega) tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    ((continuous_subtypeVal.tendsto y).comp ha) tendsto_const_nhds hx y.property ht
    (.of_forall fun _ => hx) (.of_forall fun i => (a i).property)

open scoped Classical in
def windingKernel (hn : 0 < n) (hb : 0 < b) (ht : 0 < t) (hx : inside x) :
    Kernel (Coord (n+1)) (State (n+1)) where
  toFun y := if _ : y ∈ {y | inside y} then Bridge.measure b t x y else Measure.dirac 0
  measurable' := (measurable_family (windingLaw_cont hn hb ht hx)).dite measurable_const inside_meas

theorem windingKernel_apply (hn : 0 < n) (hb : 0 < b) (ht : 0 < t)
    (hx : inside x) (hy : inside y) :
    windingKernel hn hb ht hx y = Bridge.measure b t x y := by simp [windingKernel,hy]

instance windingKernel_markov (hn : 0 < n) (hb : 0 < b) (ht : 0 < t) (hx : inside x) :
    IsMarkovKernel (windingKernel hn hb ht hx) where
  isProbabilityMeasure y := by
    by_cases h : inside y
    · rw [windingKernel_apply hn hb ht hx h]
      exact (Bridge.density_law (by omega) hx h ht hb.ne').1
    · simp [windingKernel,h]
      infer_instance

theorem winding_characteristic (hn : 0 < n) (hb : 0 < b) (ht : 0 < t)
    (hx : inside x) (hy : inside y) (v : State (n+1)) :
    let K := windingKernel hn hb ht hx
    charFun (K y) v = Bridge.phi b t x y v ∧
      ‖charFun (K y) v‖ ≤ exp (-(t * (min 1 (b^2) * (∑ i, v i^2) / 2))) := by
  dsimp only
  rw [windingKernel_apply hn hb ht hx hy,(Bridge.density_law (by omega) hx hy ht hb.ne').2.1]
  exact ⟨rfl,Bridge.phi_bound (by omega) hx hy ht b v⟩

theorem radial_density {Q : ℝ → ProbabilityMeasure (Coord (n+1))}
    (h : JacobiLaw 0 x Q) (hn : 0 < n) (hx : inside x) (ht : 0 < t) :
    (Q t : Measure _) = (Yor.uniform n).withDensity
      (fun z => ENNReal.ofReal (radialDensity t x z)) := by
  have ref := Koornwinder.reference n
  rw [density_shapes h hn hx.simplex ht,Yor.uniform_eq ref,← law_shapes 0 ref]
  apply withDensity_congr_ae
  filter_upwards [SimplexJacobi.support (shapes 0)] with z hz
  rw [radialDensity,Reduced.heat,Reduced.lift_drop hx.2,Reduced.lift_drop hz.2]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}

theorem density_pair (hn : 0 < n) (hb : 0 < b) (ht : 0 < t) (hx : inside x)
    {Y : ℝ → Ω → Coord (n+1)} {Z : Ω → State (n+1)}
    {F : State (n+1) → Coord (n+1) → ℂ}
    (h : Winding.Exact b t x (marginal P Y) F)
    (q : Winding.Estimate P (Y t) Z F b t) :
    P.map (fun ω => (Y t ω,Z ω)) =
      ((Yor.uniform n).withDensity (fun y => ENNReal.ofReal (radialDensity t x y))).compProd
        (windingKernel hn hb ht hx) := by
  have e : condDistrib Z (Y t) P =ᵐ[P.map (Y t)] windingKernel hn hb ht hx := by
    apply kernel_eq_map q.radial
    filter_upwards [q.interior,q.density hb.ne' ht] with ω hw hd
    rw [hd.1,windingKernel_apply hn hb ht hx hw]
    have H : (fun v => F v (Y t ω)) = Bridge.phi b t x (Y t ω) :=
      funext (Bridge.exact_phi h (by omega) hx hw ht)
    simp only [Winding.pdf,Bridge.measure,Bridge.pdf,H]
  rw [← radial_density h.1 hn hx ht,← compProd_map_condDistrib q.radial.aemeasurable
    q.angle.aemeasurable]
  exact Measure.compProd_congr e

theorem radial_probability (hn : 0 < n) (hx : inside x) (ht : 0 < t) :
    IsProbabilityMeasure ((Yor.uniform n).withDensity
      (fun y => ENNReal.ofReal (radialDensity t x y))) := by
  rw [← radial_density (JacobiProcess.radial_law 0 hx.simplex) hn hx ht]
  infer_instance

open Berger (polarTrace polarRead_meas polar_eq polar_law)

variable {z : Sphere (n+1)} {Y : ℝ → Ω → Sphere (n+1)} {η : ℝ → Ω → State (n+1)}

/-- Lines 1202–1211. Both densities for any solution of the intrinsic
martingale problem, with any continuous choice of arguments. -/
theorem sphere_densities (hn : 0 < n) (hb : 0 < b) (ht : 0 < t)
    (hne : ∀ i, position z i ≠ 0) (p : SphereBM b hb.ne' P ℱ Y)
    (hi : ∀ᵐ ω ∂P, Y 0 ω = z) (e : Berger.Arguments P (ambientPath Y) η) :
    let x := masses (position z)
    let L := fun ω => masses (position (Y t ω))
    let Z := fun ω => η t ω - η 0 ω
    let U := (Yor.uniform n).withDensity (fun y => ENNReal.ofReal (radialDensity t x y))
    let V := windingKernel hn hb ht (initial_inside hne)
    P.map (fun ω => (L ω,Z ω)) = U.compProd V ∧ P.map L = U ∧
      (condDistrib Z L P =ᵐ[U] V) ∧
      ∀ y, inside y → V y = volume.withDensity (fun a => ENNReal.ofReal (Bridge.pdf b t x y a)) := by
  intro x L Z U V
  have hn' : 2 ≤ n+1 := by omega
  have hx := initial_inside hne
  obtain ⟨Q,_,W,q,g,_,f,_⟩ :=
    Winding.sphere_density hn' hb.ne' (position z) (BergerMetric.sphere z) hne
  obtain ⟨F,H,h,_⟩ := f ⟨t,ht.le⟩ ht
  have a := start_position hi
  have E := p.ambient.law q (by
    rw [Measure.map_congr (show ambientPath Y 0 =ᵐ[P] fun _ => position z from a),
      Measure.map_congr (show W 0 =ᵐ[(Q : Measure _)] fun _ => position z from g.mono fun _ hw => hw.1)]
    simp)
  have ep := polar_law p.ambient.toMoments.trace_meas q.toMoments.trace_meas E
  have m₁ : Measurable (polarTrace (ambientPath Y)) := by
    rw [polar_eq]
    exact polarRead_meas.comp p.ambient.toMoments.trace_meas
  have m₂ : Measurable (polarTrace W) := by
    rw [polar_eq]
    exact polarRead_meas.comp q.toMoments.trace_meas
  let eval := fun w : ℝ≥0 → Coord (n+1) × State (n+1) => w ⟨t,ht.le⟩
  have mev : Measurable eval := measurable_pi_apply _
  have G := congrArg (Measure.map eval) ep
  rw [Measure.map_map mev m₁,Measure.map_map mev m₂] at G
  have mL : Measurable L := (mev.comp m₁).fst
  have mA : Measurable (wind (ambientPath Y) t) := (mev.comp m₁).snd
  have eq : wind (ambientPath Y) t =ᵐ[P] Z :=
    (e.increments hn' p.ambient a hne).mono fun _ hv => hv t ht.le
  have G' : P.map (fun ω => (L ω,wind (ambientPath Y) t ω)) = U.compProd V :=
    G.trans (density_pair hn hb ht hx H h)
  have hp : IsProbabilityMeasure U := radial_probability hn hx ht
  have el : P.map L = U := by
    rw [← Measure.fst_map_prodMk₀ mL.aemeasurable mA.aemeasurable,G',Measure.fst_compProd]
  have ez : (fun ω => (L ω,Z ω)) =ᵐ[P] (fun ω => (L ω,wind (ambientPath Y) t ω)) :=
    eq.mono fun _ hz => Prod.ext rfl hz.symm
  refine ⟨(Measure.map_congr ez).trans G',el,?_,
    fun _ hy => windingKernel_apply hn hb ht hx hy⟩
  rw [← condDistrib_congr_left eq,← el]
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable mL mA
  rw [el,G']

end FlagAreas.Manuscript
