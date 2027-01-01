module

public import FlagAreas.Gaussian.Independent

/-! Conditional independence given the radial observations up to a common horizon. -/

open Filter Topology MeasureTheory Set FlagAreas.Patching FlagAreas.Geometry FlagAreas.Endpoint
open scoped NNReal

@[expose] public noncomputable section

namespace FlagAreas.Gaussian

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {s t : ℝ} {Y : ℝ → Ω → Coord n} {A : ℝ → Ω → State n}
    {Z W : ℝ → Ω → ℂ} {f g : Ω → ℂ} {u : Coord n} {b : ℝ} {k : Index n}
    {E : Set Ω} {S T : ℝ≥0}
    {B : Cov n} {U : ℝ → Ω → Frame n} {r : Fin n} {a : Coord n}
    {τ : ℕ → ℝ≥0} {v : ℕ → Coord n} {d : ℕ}

open ProbabilityTheory

variable [IsProbabilityMeasure P]

def meshKernel (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℝ → Ω → Coord n)
    (A : ℝ → Ω → State n) (τ : ℕ → ℝ≥0) (d : ℕ) (T : ℝ≥0) :
    @Kernel Ω (Blocks n d) (history Y T) _ :=
  @condDistrib Ω Ω (Blocks n d) _ _ _ m (history Y T) (increments A τ d) id P _

instance mesh_markov (τ : ℕ → ℝ≥0) (d : ℕ) (T : ℝ≥0) :
    IsMarkovKernel (meshKernel P Y A τ d T) := by
  unfold meshKernel
  infer_instance

theorem MeshFormula.fourier (h : MeshFormula B P Y A) (hy : Observed ℱ Y)
    (ha : ∀ t : ℝ≥0, Measurable (A t)) (hτ : Monotone τ) (ht : τ d ≤ T)
    (w : Frequencies n d) :
    ∀ᵐ x ∂P, charFun ((meshKernel P Y A τ d T x).map (WithLp.toLp 2)) w =
      jointExp (blockCov B Y τ d x) w := by
  have hc : Continuous (jointPhase w) := by unfold jointPhase; fun_prop
  have hm : Measurable (increments A τ d) :=
    Measurable.of_eval fun i => (ha (τ (i.val+1))).sub (ha (τ i.val))
  have hi : Integrable (fun x => jointPhase w (increments A τ d x)) P :=
    (integrable_const (1:ℝ)).mono' (hc.measurable.comp hm).aestronglyMeasurable
      (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have hid : @Measurable Ω Ω m (history Y T) id :=
    fun _ h => (history_le hy T).trans (ℱ.le T) _ h
  have H := condExp_ae_eq_integral_condDistrib hid hm.aemeasurable hc.stronglyMeasurable hi
  rw [MeasurableSpace.comap_id] at H
  filter_upwards [H.symm.trans (h hτ ht w)] with x hx
  rw [joint_fourier]
  exact hx

def ConditionalIncrements (B : Cov n) (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → Coord n) (A : ℝ → Ω → State n) : Prop :=
  ∀ {τ : ℕ → ℝ≥0} {d : ℕ} {T : ℝ≥0}, Monotone τ → τ d ≤ T →
    ∀ᵐ x ∂P, Independent (meshKernel P Y A τ d T x) (blockCov B Y τ d x)

theorem MeshFormula.conditional (h : MeshFormula B P Y A) (hy : Observed ℱ Y)
    (ha : ∀ t : ℝ≥0, Measurable (A t)) (hs : ∀ i j, B i j = B j i) :
    ConditionalIncrements B P Y A := by
  intro τ d T hτ ht
  let : ∀ x, IsProbabilityMeasure (meshKernel P Y A τ d T x) :=
    (mesh_markov (P := P) (Y := Y) (A := A) τ d T).isProbabilityMeasure
  refine simultaneous_joint (K := fun x => meshKernel P Y A τ d T x) ?_ (h.fourier hy ha hτ ht)
  intro x i j k
  simp only [blockCov,Pi.sub_apply,covariance_symm hs Y _ x j k]

end FlagAreas.Gaussian
