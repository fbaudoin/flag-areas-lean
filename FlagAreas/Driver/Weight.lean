module

public import FlagAreas.Driver.Clip

/-! Quadratic estimate for the change of a predictable coefficient on refinements. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {X : ℝ → Ω → ℝ} {H : Mat n → ℝ} [IsProbabilityMeasure P]

def weighted (H : Mat n → ℝ) (f : Mat n × Mat n → ℝ) (z : Mat n × Mat n) :=
  H z.1 * f z

def changeWeight (H : Mat n → ℝ) (f : Mat n × Mat n → ℝ) (p : Frame n × Frame n)
    (V : Frame n) := (H p.2 - H p.1) * view f p.1 V

def diffWeight (H : Mat n → ℝ) (f : Mat n × Mat n → ℝ) (z : PairParam n × Mat n) :=
  (H z.1.2.1 - H z.1.1) * f (z.1.1,z.2)

def testWeight (H : Mat n → ℝ) (f : Mat n × Mat n → ℝ) (z : PairParam n × Mat n) : ℂ :=
  Complex.ofReal (2 * z.1.2.2.1 * diffWeight H f z + z.1.2.2.2 * (diffWeight H f z)^2)

theorem weight_smooth (hH : ContDiff ℝ 2 H) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (testWeight H f) := by
  have K : ContDiff ℝ 2 (diffWeight H f) :=
    ((hH.comp contDiff_fst.snd.fst).sub (hH.comp contDiff_fst.fst)).mul
      (hf.comp (contDiff_fst.fst.prodMk contDiff_snd))
  exact Complex.ofRealCLM.contDiff.comp
    (((contDiff_const.mul contDiff_fst.snd.snd.fst).mul K).add
      (contDiff_fst.snd.snd.snd.mul (K.pow 2)))

def weightDrift (D : Directions n) (H : Mat n → ℝ) (f : Mat n × Mat n → ℝ)
    (p : Frame n × Frame n × Coeff) (V : Frame n) :=
  matrixOperator D (fun M => testWeight H f (pairParam p,M)) V

theorem weight_zero (V : Frame n) (c : Coeff) : weightDrift D H f (V,V,c) V = 0 := by
  have K (M : Mat n) : testWeight H f (pairParam (V,V,c), M) = 0 := by
    simp [pairParam,testWeight,diffWeight]
  simp [weightDrift,matrixOperator,K]

omit [IsProbabilityMeasure P] in
theorem weight_control (hH : ContDiff ℝ 2 H) (hf : ContDiff ℝ 2 f)
    (hz : ∀ V : Frame n, f (V,V) = 0)
    (p : ContinuousFrame P ℱ U) (problem : MatrixProblem D P ℱ U) :
    Tagged.Controlled P ℱ U (changeWeight H f) (weightDrift D H f) := by
  have K : Continuous (fun V : Frame n => H V) := hH.continuous.comp continuous_subtypeVal
  refine ⟨frame_observed p, p.paths, ?_, ?_, ?_, ?_⟩
  · exact ((K.comp continuous_fst.snd).sub (K.comp continuous_fst.fst)).mul
      ((view_cont hf).comp (continuous_fst.fst.prodMk continuous_snd))
  · exact parameter_drift (show Continuous (pairParam (n := n)) by unfold pairParam; fun_prop)
      (weight_smooth hH hf) D
  · intro x y
    simp [changeWeight,view,hz]
  · intro a
    exact problem (fun M => testWeight H f (pairParam a,M))
      ((weight_smooth hH hf).comp (contDiff_const.prodMk contDiff_id))

omit m in
theorem weight_eq (M L : Mesh T) (ht : 0 ≤ T) (hL : L.time N (L.size N) = T) (x : Ω) :
    Tagged.meshSum (changeWeight H f) U (M.tags L ht) N x =
      splitSum H f U M L N N x - meshSum (view (weighted H f)) U (M.overlay L ht) N x := by
  simp only [Tagged.meshSum,Tagged.increments,Mesh.tags,Mesh.overlay,changeWeight,
    meshSum,increments,view,weighted,sub_mul]
  rw [Finset.sum_sub_distrib,block_sum]
  congr 1
  unfold splitSum cellSum
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rw [Nat.mul_add_div (lt_of_le_of_lt (Nat.zero_le j) hj'),Nat.div_eq_of_lt hj',
    add_zero,add_assoc,M.joined_cell L ht hL hi' hj'.le,
    M.joined_cell L ht hL hi' (Nat.succ_le_of_lt hj')]
  rfl


theorem weight_close (hH : ContDiff ℝ 2 H) (hf : ContDiff ℝ 2 f)
    (hz : ∀ V : Frame n, f (V,V) = 0)
    (p : ContinuousFrame P ℱ U) (problem : MatrixProblem D P ℱ U)
    (ht : 0 ≤ T) (M L : Mesh T) :
    Close P (fun N => splitSum H f U M L N N) (meshSum (view (weighted H f)) U M) := by
  have hw : ContDiff ℝ 2 (weighted H f) := (hH.comp contDiff_fst).mul hf
  have hwz (V : Frame n) : weighted H f (V,V) = 0 := by simp [weighted,hz]
  refine Close.trans ?_ (matrix_close hw hwz p problem ht (M.overlay L ht) M)
  intro ε hε
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ =>
    h.trans_le measureReal_nonneg, ?_⟩
  intro η hη
  have hc : CompactSpace (Frame n) := inferInstance
  have K := @Tagged.Controlled.tail (Frame n) Ω _ hc _ P _ ℱ U T _ _ (weight_control hH hf hz p problem) _ (M.tags L ht) ht 0 (le_refl 0)
    (by simp [weight_zero]) ε η hε (show 0*T < η * (min ε 1)^2 by rw [zero_mul]; positivity)
  filter_upwards [K,L.finish] with N hN hL
  simp only [weight_eq M L ht hL] at hN
  exact hN

theorem Integral.ito_close (h : Integral P ℱ U f X)
    (hH : ContDiff ℝ 2 H) (hf : ContDiff ℝ 2 f)
    (hz : ∀ V : Frame n, f (V,V) = 0)
    (p : ContinuousFrame P ℱ U) (problem : MatrixProblem D P ℱ U)
    (ht : 0 ≤ T) (M : Mesh T) :
    Close P (ito H U X M) (meshSum (view (weighted H f)) U M) := by
  obtain ⟨k,hk,hk'⟩ := diagonal (h.split hH.continuous ht M (Mesh.uniform T))
  exact hk'.symm.trans (weight_close hH hf hz p problem ht M ((Mesh.uniform T).reindex hk))

theorem Integral.ito_limit (h : Integral P ℱ U f X)
    (hH : ContDiff ℝ 2 H) (hf : ContDiff ℝ 2 f)
    (hz : ∀ V : Frame n, f (V,V) = 0)
    (p : ContinuousFrame P ℱ U) (problem : MatrixProblem D P ℱ U) :
    ∃ Y, Integral P ℱ U (weighted H f) Y ∧
      ∀ T, 0 ≤ T → ∀ M : Mesh T, TendstoInMeasure P (ito H U X M) atTop (Y T) := by
  have hw : ContDiff ℝ 2 (weighted H f) := (hH.comp contDiff_fst).mul hf
  have hwz (V : Frame n) : weighted H f (V,V) = 0 := by simp [weighted,hz]
  obtain ⟨Y,hY⟩ := integral_exists p problem hw hwz
  exact ⟨Y,hY,fun _ ht M => near (h.ito_close hH hf hz p problem ht M) (hY.2 _ ht M)⟩

end FlagAreas.Driver
