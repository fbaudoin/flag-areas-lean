module

public import FlagAreas.Berger.Directions

/-! The Berger frame problem, with tests in transposed coordinates. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {V : Frame n}
    {r : Fin n} {b : ℝ} {f : Test n}

def flipPath (U : ℝ → Ω → Frame n) (t : ℝ) (ω : Ω) := flipFrame (U t ω)

theorem flip_cont (p : ContinuousFrame P ℱ U) : ContinuousFrame P ℱ (flipPath U) := by
  have hc : Continuous (flipFrame (n := n)) :=
    (flip_smooth.continuous.comp continuous_subtypeVal).subtype_mk _
  exact ⟨fun t i j => p.entry t j i,fun t ht i j => p.negative t ht j i,
    p.paths.mono fun _ h => hc.comp_continuousOn h⟩

/-- A column of the unitary model, expressed as a row after transposition. -/
structure Model (b : ℝ) (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (U : ℝ → Ω → Frame n) : Prop where
  cont : ContinuousFrame P ℱ U
  problem : MatrixProblem (basis b) P ℱ (flipPath U)

theorem Model.test (p : Model b P ℱ U) {F : Mat n → ℂ} (h : ContDiff ℝ 2 F) :
    let G (t : ℝ) (ω : Ω) := matrixOperator (moving (basis b) (U t ω)) F (U t ω)
    LocalTest P ℱ (fun t ω => F (U t ω)) G ∧ BoundedTest P (fun t ω => F (U t ω)) G := by
  let G (M : Mat n) := F Mᵀ
  have hg : ContDiff ℝ 2 G := h.comp flip_smooth
  have hl := p.problem G hg
  have hb := (flip_cont p.cont).bounded (basis b) hg
  have he (t : ℝ) (ω : Ω) : matrixOperator (basis b) G (flipPath U t ω) =
      matrixOperator (moving (basis b) (U t ω)) F (U t ω) :=
    (move_operator _ F (flipPath U t ω)).symm
  simp_rw [he] at hl hb
  exact ⟨hl,hb⟩

theorem Model.radial (p : Model b P ℱ U) (r j : Fin n) (g : ℝ → ℝ)
    (F : Mat n → ℂ) (hc : ContDiff ℝ 2 F)
    (he : ∀ M, F M = ↑(g (masses (M r) j)))
    (hg : ∀ X : Frame n, ContDiffAt ℝ 2
      (fun z : Coord n × Coord n => (g (z.1 j) : ℂ)) (weights X r, 0)) :
    LocalTest P ℱ (fun t ω => g (weights (U t ω) r j))
      (fun t ω => radialGenerator (n - 1 : ℝ) g (weights (U t ω) r j)) := by
  have E (X : Frame n) : matrixOperator (moving (basis b) X) F X =
      ↑(radialGenerator (n - 1 : ℝ) g (weights X r j)) := by
    rw [funext he]
    let φ (y : Coord n) := (g (y j) : ℂ)
    change squares (moving (basis b) X) X r 0 (fun y _ => φ y) = _
    rw [squares_radial _ X r 0 φ (hg X),berger_data]
    exact (polar_radial (berger b) (X r) φ 0).trans (jointGenerator_radial _ _ _ _)
  have H := (p.test hc).1
  simp_rw [E,he] at H
  exact LocalTest.of_complex H

variable [IsProbabilityMeasure P]

theorem Model.nonexit (p : Model b P ℱ U) (hn : 2 ≤ n) (hv : InChart V r)
    (init : ∀ᵐ ω ∂P, U 0 ω = V) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → InChart (U t ω) r := by
  apply frame_nonexit (ℱ := ℱ) _ hn hv p.cont.paths init
  intro j δ hδ
  apply p.radial r j _ (matrixBarrier r j δ) (matrixBarrier_smooth r j hδ) (fun _ => rfl)
  intro X
  have hc : ContDiffAt ℝ 2 (fun z : Coord n × Coord n => δ + z.1 j)
      (weights X r, (0 : Coord n)) := by fun_prop
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp _
    (hc.log (add_pos_of_pos_of_nonneg hδ (weights_mem X r j).1).ne').neg

theorem Model.interior (p : Model b P ℱ U) (hn : 2 ≤ n) (hv : InChart V r)
    (init : ∀ᵐ ω ∂P, U 0 ω = V) :
    InteriorPaths P (massPath (rowPath U r)) (wind (rowPath U r)) := by
  have H := p.nonexit hn hv init
  have hc := (p.cont.lift H).closed r
  refine ⟨hc.radial,hc.angle,?_⟩
  filter_upwards [H,hc.paths] with ω hω hp
  exact ⟨hp.1,hp.2.1,fun t ht j => ⟨weight_pos _ _ (hω t ht) j,(hp.2.2 t ht j).2⟩⟩


theorem Model.log_paths (p : Model b P ℱ U) (hn : 2 ≤ n) (hv : InChart V r)
    (init : ∀ᵐ ω ∂P, U 0 ω = V) :
    let L := logState (initialAngles V r) (rowPath U r)
    ∀ᵐ ω ∂P, ContinuousOn (fun t => L t ω) (Ici 0) ∧
      ∀ t, 0 ≤ t → rowExp (L t ω) = U t ω r := by
  have H := p.nonexit hn hv init
  have hU : Continuous (fun X : Frame n => (X : Mat n)) := continuous_subtypeVal
  filter_upwards [(p.cont.lift H).paths,H,init] with ω hω hne hi
  have hc (j : Fin n) := (hU.matrix_elem r j).comp_continuousOn hω.1
  constructor
  · apply continuousOn_pi.mpr
    intro j
    have hl := (hc j).norm.log (fun t ht => norm_ne_zero_iff.mpr (hne t ht j))
    have hw := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp_continuousOn hω.2
    exact hl.ofReal.add ((continuousOn_const.add hw).ofReal.mul continuousOn_const)
  · intro t ht
    funext j
    have he := increment_phase (z := fun s => U s ω r j) (hc j) (fun s hs => hne s hs j) ht
    rw [hi] at he
    simpa only [rowExp,logState,initialAngles,Complex.exp_add,← Complex.ofReal_exp,
      rowPath,Real.exp_log (norm_pos_iff.mpr (hne t ht j)),wind,max_eq_left ht,
      WithLp.ofLp_toLp] using he

open FlagAreas.Patching

theorem Model.chart (p : Model b P ℱ U) (hn : 2 ≤ n) (hv : InChart V r)
    (init : ∀ᵐ ω ∂P, U 0 ω = V)
    (hf : SmoothTest f) (L : Row n) :
    ChartTest P ℱ (logState (initialAngles V r) (rowPath U r))
      (fun t ω => f (weights (U t ω) r) (wind (rowPath U r) t ω))
      (fun t ω => angularGenerator (berger b) f (weights (U t ω) r) (wind (rowPath U r) t ω)) L := by
  let a := initialAngles V r
  have H := p.log_paths hn hv init
  obtain ⟨F,hF,hlocal⟩ := local_extension a L hf
  let G (M : Mat n) := F (M r)
  have hG : ContDiff ℝ 2 G := hF.comp (row_smooth r)
  obtain ⟨δ,hd,hh⟩ := Metric.eventually_nhds_iff.mp hlocal.eventually_nhds
  refine ⟨δ,_,_,hd,(p.test hG).1,(p.test hG).2,?_,?_⟩
  · have hc : Continuous (fun X : Frame n => G X) := hG.continuous.comp continuous_subtypeVal
    exact p.cont.paths.mono fun ω hω => hc.comp_continuousOn hω
  · filter_upwards [H,p.nonexit hn hv init] with ω hω hne
    intro t ht hdist
    have hl := hh hdist
    have h₁ := hl.self_of_nhds
    have h₂ := local_operator hl (moving (basis b) (U t ω)) (U t ω) r (hω.2 t ht)
    rw [hω.2 t ht,logState_angles] at h₁
    rw [logState_angles,squares_eq _ _ _ _ (hne t ht) f
      (hf _ (weight_pos _ _ (hne t ht))),berger_data] at h₂
    exact ⟨h₁.symm,(h₂.trans (polar_apply (berger b) _ (weight_pos _ _ (hne t ht)) f _)).symm⟩

theorem Model.dynkin (p : Model b P ℱ U) (hn : 2 ≤ n) (hv : InChart V r)
    (init : ∀ᵐ ω ∂P, U 0 ω = V)
    (hf : SmoothTest f) (hb : BoundedTest P
      (fun t ω => f (weights (U t ω) r) (wind (rowPath U r) t ω))
      (fun t ω => angularGenerator (berger b) f (weights (U t ω) r) (wind (rowPath U r) t ω)))
    (s : ℝ) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => ∫ ω, f (weights (U t ω) r) (wind (rowPath U r) t ω) ∂P)
      (∫ ω, angularGenerator (berger b) f (weights (U s ω) r) (wind (rowPath U r) s ω) ∂P)
      (Ici 0) s := by
  let a := initialAngles V r
  have H := p.log_paths hn hv init
  refine chart_dynkin hb (p.cont.observed r a) univ ?_
    (H.mono fun _ hω => ⟨hω.1,fun _ _ => trivial⟩) s hs
  exact fun L _ => p.chart hn hv init hf L

end FlagAreas.Berger
