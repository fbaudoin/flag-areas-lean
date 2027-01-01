module

public import FlagAreas.Stratonovich.Randomize
public import FlagAreas.Stratonovich.Mask
public import FlagAreas.Driver.Matrix

/-! Quadratic accuracy of the local approximations to a stochastic integral. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Stratonovich

open Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

variable {X : ℝ → Ω → ℝ}

def error (f : Mat n × Mat n → ℝ) (U : ℝ → Ω → Frame n) (X : ℝ → Ω → ℝ)
    (M : Mesh T) (N : ℕ) (x : Ω) (i : ℕ) :=
  view f (U (M.time N i) x) (U (M.time N (i+1)) x) -
    (X (M.time N (i+1)) x - X (M.time N i) x)

theorem constant (Z : Ω → ℝ) :
    TendstoInMeasure P (fun _ : ℕ => Z) atTop Z := by
  simp [tendstoInMeasure_iff_measureReal_norm]; intro ε he; simp [he.not_ge]

theorem fixed_signs (h : Integral P ℱ U f X) (ht : 0 ≤ T) (M L : Mesh T)
    (N : ℕ) (b : Signs) :
    TendstoInMeasure P (fun k x => signed (block (view f) U M L N k x) (M.size N) b)
      atTop (fun x => signed (error f U X M N x) (M.size N) b) := by
  unfold signed
  apply Driver.sum
  intro i hi
  have H := h.cell (M.nonneg ht N i) (M.step ht N i) (M.mem ht (Finset.mem_range.mp hi)).2 L
  have H' := Driver.sub (constant (fun x =>
    view f (U (M.time N i) x) (U (M.time N (i+1)) x))) H
  cases hb : b i
  · simpa only [block,error,Bool.false_eq_true,ite_false,neg_one_mul] using scalar H' (-1)
  simpa only [block,error,ite_true] using H'

theorem accuracy (h : Integral P ℱ U f X) (hf : ContDiff ℝ 2 f)
    (hz : ∀ V : Frame n, f (V,V) = 0)
    (p : ContinuousFrame P ℱ U) (problem : MatrixProblem D P ℱ U)
    (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (fun N x => energy (error f U X M N x) (M.size N))
      atTop (fun _ => 0) := by
  apply randomize
  · intro N i
    have hu (j : ℕ) := (frame_observed p _ (M.nonneg ht N j)).mono (ℱ.le _)
    have hx (j : ℕ) := (h.1 _ (M.nonneg ht N j)).mono (ℱ.le _) le_rfl
    exact ((view_cont hf).comp_stronglyMeasurable ((hu i).prodMk (hu (i+1)))).measurable.sub
      ((hx (i+1)).sub (hx i))
  intro b
  obtain ⟨k,hk,hk'⟩ := Driver.diagonal (fun N => fixed_signs h ht M (Mesh.uniform T) N (b N))
  exact near hk'.symm (signed_limit hf hz p problem ht M ((Mesh.uniform T).reindex hk) b)

end FlagAreas.Stratonovich
