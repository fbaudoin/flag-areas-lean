module

public import FlagAreas.Driver.Riemann
public import FlagAreas.Driver.Continuity

/-! Identification of zero-velocity sums by their compensated characteristic functions. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

variable {X : ℝ → Ω → ℝ} {H : Mat n → ℝ} [IsProbabilityMeasure P]

variable {g : Frame n → ℝ}

def Centered (D : Directions n) (f : Mat n × Mat n → ℝ) (g : Frame n → ℝ) :=
  ∀ (u : ℝ) (V : Frame n), drift D (fun z => u * f z) V V = ↑(u * g V) * Complex.I

theorem centered_of_jets {w : Frame n → Fin n → Fin n → ℝ}
    (h : ∀ (V : Frame n) i j, Jet (fun s => f (V,flow V (D i j) s)) 0 0 (w V i j))
    (hw : ∀ V, (∑ i, ∑ j, w V i j) / 2 = g V) : Centered D f g := by
  intro u V
  have K (i j : Fin n) : Jet (fun s => u * f (V,flow V (D i j) s)) 0 0 (u * w V i j) := by
    simpa only [mul_zero] using (h V i j).scale u
  rw [symbol (v := fun _ _ => 0) (w := fun i j => u * w V i j) D V K]
  simp [← Finset.mul_sum,mul_div_assoc,hw]

theorem Centered.limit (h : Centered D f g) (p : ContinuousFrame P ℱ U)
    (hz' : ∀ V : Frame n, f (V,V) = 0) (hg : Continuous g) (hi : Integral P ℱ U f X) (ht : 0 ≤ T) (M : Mesh T) (u : ℝ) :
    TendstoInMeasure P (fun N x => partialSum (view (fun z => u * f z))
      (drift D (fun z => u * f z)) (shifted U 0 x) M N (M.size N))
      atTop (fun x => u * (X T x - timeIntegral g U T x)) := by
  have K := hi.interval (s := 0) le_rfl ht M
  have hz : ∀ᵐ x ∂P, X 0 x = 0 := hi.start hz'
  have K' : TendstoInMeasure P (meshSum (view f) (fun t x => shifted U 0 x t) M) atTop (X T) :=
    K.congr_right (by filter_upwards [hz] with x hx; simp [hx])
  apply (scalar (sub K' (drift_limit p hg ht M)) u).congr_left
  intro N
  filter_upwards with x
  simp [partialSum,step,h u,meshSum,increments,view,left,Finset.sum_sub_distrib,
    Finset.mul_sum,mul_sub,mul_assoc]

theorem zero_of_wave {Y : Ω → ℝ} (hm : AEMeasurable Y P)
    (h : ∀ u : ℝ, (∫ x, wave (u * Y x) ∂P) = 1) : ∀ᵐ x ∂P, Y x = 0 := by
  have H : P.map Y = Measure.dirac 0 := by
    apply Measure.ext_of_charFun
    funext u
    rw [charFun_dirac,charFun_apply,integral_map hm (by fun_prop)]
    simpa [wave] using h u
  refine ae_of_ae_map hm (show ∀ᵐ y ∂P.map Y, y = 0 from ?_)
  rw [H]
  simp


theorem Centered.identify (h : Centered D f g) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hf : ContDiff ℝ 2 f)
    (hz : ∀ V : Frame n, f (V,V) = 0) (hg : Continuous g)
    (hi : Integral P ℱ U f X) (ht : 0 ≤ T) :
    X T =ᵐ[P] timeIntegral g U T := by
  let M := Mesh.uniform T
  have K := h.limit p hz hg hi ht M
  have H (u : ℝ) : ContDiff ℝ 2 (fun z => u * f z) := contDiff_const.mul hf
  have hm := (K 1).aestronglyMeasurable (fun N =>
    ((partial_meas (D := D) p (H 1) le_rfl ht M N (M.size N)).mono
      (ℱ.le _) le_rfl).aestronglyMeasurable)
  simp only [one_mul] at hm
  have hu : MeasurableSet[ℱ (0:ℝ).toNNReal] univ := by
    let _ := ℱ (0:ℝ).toNNReal
    exact .univ
  have Z (u : ℝ) : (∫ x, wave (u * (X T x - timeIntegral g U T x)) ∂P) = 1 := by
    simpa using characteristic_limit p hp (H u) (fun V => by simp [hz]) le_rfl hu
      (le_refl 0) (fun V => by rw [h u V]; simp) ht M (K u)
  exact (zero_of_wave hm.aemeasurable Z).mono fun _ he => sub_eq_zero.mp he

theorem Centered.converges (h : Centered D f g) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hf : ContDiff ℝ 2 f)
    (hz : ∀ V : Frame n, f (V,V) = 0) (hg : Continuous g)
    (ht : 0 ≤ T) (M : Mesh T) :
    TendstoInMeasure P (meshSum (view f) U M) atTop (timeIntegral g U T) := by
  obtain ⟨X,hi⟩ := integral_exists p hp hf hz
  exact (hi.2 T ht M).congr_right (h.identify p hp hf hz hg hi ht)

end FlagAreas.Driver
