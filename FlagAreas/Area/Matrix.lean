module

public import FlagAreas.Area.Vanishing

/-! Vanishing mesh sums for smooth two-point tests of a matrix diffusion. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Patching
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Area

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}

theorem frame_observed (p : ContinuousFrame P ℱ U) (t : ℝ) (ht : 0 ≤ t) :
    StronglyMeasurable[ℱ t.toNNReal] (U t) := by
  let R := {z : Fin n → Fin n → ℂ // Matrix.of z ∈ unitaryGroup (Fin n) ℂ}
  let toFrame (z : R) : Frame n := ⟨Matrix.of z.val, z.property⟩
  have hc : Continuous toFrame := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal)
  let Z (ω : Ω) : R := ⟨fun i j => U t ω i j, (U t ω).property⟩
  have he := p.entry t.toNNReal
  rw [Real.coe_toNNReal _ ht] at he
  let _ := ℱ t.toNNReal
  have hm : Measurable Z := Measurable.subtype_mk (f := fun ω i j => U t ω i j)
    (Measurable.of_eval fun i => Measurable.of_eval fun j => he i j)
  exact hc.comp_stronglyMeasurable hm.stronglyMeasurable

abbrev Param (n : ℕ) := Mat n × (ℝ × ℝ)

def param (p : Frame n × Coeff) : Param n := (p.1, p.2.1.val, p.2.2.val)

def weighted (f : Mat n × Mat n → ℝ) (z : Param n × Mat n) : ℂ :=
  Complex.ofReal (2 * z.1.2.1 * f (z.1.1,z.2) + z.1.2.2 * (f (z.1.1,z.2))^2)

def view (f : Mat n × Mat n → ℝ) (V W : Frame n) : ℝ := f (V,W)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def d₂ (H : Mat n) (F : E × Mat n → ℂ) (z : E × Mat n) : ℂ :=
  fderiv ℝ F z (0, z.2 * H)

theorem weighted_smooth {f : Mat n × Mat n → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (weighted f) := by
  have h := hf.comp (show ContDiff ℝ 2 (fun z : Param n × Mat n => (z.1.1,z.2)) by fun_prop)
  unfold weighted
  exact Complex.ofRealCLM.contDiff.comp
    (((contDiff_const.mul contDiff_fst.snd.fst).mul h).add
      (contDiff_fst.snd.snd.mul (h.pow 2)))

theorem d₂_smooth {F : E × Mat n → ℂ} (h : ContDiff ℝ 2 F) (H : Mat n) :
    ContDiff ℝ 1 (d₂ H F) :=
  (h.fderiv_right (by norm_num)).clm_apply
    (contDiff_const.prodMk (contDiff_snd.mul contDiff_const))

theorem d₂_deriv {F : E × Mat n → ℂ} (h : Differentiable ℝ F)
    (H : Mat n) (a : E) (V : Frame n) (t : ℝ) :
    deriv (fun s => F (a, flow V H s)) t = d₂ H F (a, flow V H t) := by
  exact ((h _).hasFDerivAt.comp_hasDerivAt t (f := fun s => (a, flow V H s))
    ((hasDerivAt_const t a).prodMk (flow_deriv V H t))).deriv

def matrixDrift (D : Directions n) (f : Mat n × Mat n → ℝ) (p : Frame n × Coeff)
    (V : Frame n) := matrixOperator D (fun M => weighted f (param p,M)) V

theorem parameter_drift {Q : Type*} [TopologicalSpace Q] {param : Q → E}
    (hp : Continuous param) {H : E × Mat n → ℂ} (hs : ContDiff ℝ 2 H)
    (D : Directions n) : Continuous (fun p : Q × Frame n =>
      matrixOperator D (fun M => H (param p.1,M)) p.2) := by
  let R (p : Q × Frame n) : E × Mat n := (param p.1, p.2)
  have hc : Continuous R := by exact (hp.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)
  have h (A : Mat n) : Continuous (d₂ A (d₂ A H)) :=
    ((d₂_smooth hs A).continuous_fderiv (by norm_num)).clm_apply
      (continuous_const.prodMk (continuous_snd.mul continuous_const))
  have eq (p : Q × Frame n) (A : Mat n) :
      deriv (deriv (fun s => H (param p.1, flow p.2 A s))) 0 = d₂ A (d₂ A H) (R p) := by
    have H' : deriv (fun s => H (param p.1, flow p.2 A s)) =
        fun t => d₂ A H (param p.1, flow p.2 A t) :=
      funext (d₂_deriv (hs.differentiable (by norm_num)) A _ _)
    rw [H', d₂_deriv ((d₂_smooth hs A).differentiable (by norm_num)), flow_zero]
  change Continuous (fun p : Q × Frame n =>
    (∑ i, ∑ j, deriv (deriv (fun s => H (param p.1, flow p.2 (D i j) s))) 0) / 2)
  simp_rw [eq]
  exact Continuous.div_const (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (h (D i j)).comp hc) _


theorem drift_continuous {f : Mat n × Mat n → ℝ} (hf : ContDiff ℝ 2 f)
    (D : Directions n) : Continuous (Function.uncurry (matrixDrift D f)) :=
  parameter_drift (show Continuous (param (n := n)) by unfold param; fun_prop) (weighted_smooth hf) D

theorem matrix_controlled {f : Mat n × Mat n → ℝ} (hf : ContDiff ℝ 2 f)
    (hz : ∀ V : Frame n, f (V,V) = 0)
    (p : ContinuousFrame P ℱ U) (problem : MatrixProblem D P ℱ U) :
    Controlled P ℱ U (view f) (matrixDrift D f) := by
  refine ⟨frame_observed p, p.paths, ?_, drift_continuous hf D, hz, ?_⟩
  · exact hf.continuous.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))
  · intro a
    exact problem (fun M => weighted f (param a,M))
      ((weighted_smooth hf).comp (contDiff_const.prodMk contDiff_id))

theorem matrix_flat {f : Mat n × Mat n → ℝ} (hf : ContDiff ℝ 2 f)
    (hz : ∀ V : Frame n, f (V,V) = 0)
    (hd : ∀ (V : Frame n) (c : Coeff), matrixDrift D f (V,c) V = 0)
    (p : ContinuousFrame P ℱ U) (problem : MatrixProblem D P ℱ U) :
    Flat P ℱ U (view f) (matrixDrift D f) :=
  ⟨matrix_controlled hf hz p problem, hd⟩

end FlagAreas.Area
