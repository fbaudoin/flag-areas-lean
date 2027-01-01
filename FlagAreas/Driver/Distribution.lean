module

public import FlagAreas.Driver.Noise
public import FlagAreas.Berger.Brownian

/-! Identification of the joint increment law, including silent directions. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

open ProbabilityTheory

abbrev Axes (n : ℕ) := Fin n × Fin n
abbrev Rates (n : ℕ) := Axes n → ℝ≥0

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

def delta (B : Noise n Ω) (s t : ℝ) (x : Ω) (i : Axes n) :=
  B i.1 i.2 t x - B i.1 i.2 s x

def gaussian (c : Rates n) (r : ℝ≥0) : Measure (Axes n → ℝ) :=
  Measure.pi fun i => gaussianReal 0 (c i * r)

instance (c : Rates n) (r : ℝ≥0) : IsProbabilityMeasure (gaussian c r) := by
  unfold gaussian; infer_instance

def Diagonal (D : Directions n) (c : Rates n) :=
  ∀ u : Fin n → Fin n → ℝ,
    energy D (combine u) = (∑ i : Axes n, (c i : ℝ) * (u i.1 i.2)^2) / 2

theorem full_diagonal (n : ℕ) : Diagonal (direction (n := n)) 1 := by
  intro u
  simp [full_energy, Fintype.sum_prod_type]

def off (n : ℕ) : Rates n := fun i => if i.1 = i.2 then 0 else 1

theorem horizontal_diagonal (n : ℕ) : Diagonal horizontalDir (off n) := by
  intro u
  simp only [energy,Fintype.sum_prod_type,off,horizontalDir]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  split_ifs
  · simp [metric]
  simp [metric_combine_direction]

theorem gaussian_fourier (h : Diagonal D c) (r : ℝ≥0) (u : EuclideanSpace ℝ (Axes n)) :
    charFun ((gaussian c r).map (WithLp.toLp 2)) u =
      ↑(Real.exp (-energy D (combine (fun i j => u (i,j))) * r)) := by
  rw [gaussian,charFun_pi,h,Complex.ofReal_exp]
  simp only [charFun_gaussianReal,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,
    ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.sum_neg_distrib,Finset.sum_div,neg_mul,Finset.sum_mul]
  congr 2
  funext i
  rcases i with ⟨i,j⟩; ring


omit [IsProbabilityMeasure P] in
theorem Developed.meas (h : Developed P ℱ U B) (hs : 0 ≤ s) (i j : Fin n) :
    Measurable (B i j s) :=
  ((h i j).1 s hs).mono (ℱ.le _) le_rfl

omit [IsProbabilityMeasure P] in
theorem Developed.delta_meas (h : Developed P ℱ U B) (hs : 0 ≤ s) (ht : s ≤ t) :
    Measurable (delta B s t) :=
  Measurable.of_eval fun i => (h.meas (hs.trans ht) i.1 i.2).sub (h.meas hs _ _)

def IncrementLaw (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (B : Noise n Ω) (c : Rates n) :=
  ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∀ ⦃A⦄, MeasurableSet[ℱ s.toNNReal] A →
    (P.restrict A).map (delta B s t) = P A • gaussian c (t-s).toNNReal

theorem Developed.law (h : Developed P ℱ U B) (p : ContinuousFrame P ℱ U)
    (hp : MatrixProblem D P ℱ U) (hD : ∀ i j, Skew (D i j)) (hd : Diagonal D c) :
    IncrementLaw P ℱ B c := by
  intro s t hs ht A hA
  have : IsFiniteMeasure (P A • gaussian c (t-s).toNNReal) := ⟨by simp⟩
  apply (MeasurableEquiv.toLp 2 (Axes n → ℝ)).map_measurableEquiv_injective
  apply Measure.ext_of_charFun
  funext u
  rw [MeasurableEquiv.coe_toLp,Measure.map_map (WithLp.measurable_toLp _ _) (h.delta_meas hs ht),
    Measure.map_smul,charFun_apply,charFun_apply,
    integral_map ((WithLp.measurable_toLp _ _).comp (h.delta_meas hs ht)).aemeasurable
      (by fun_prop),integral_smul_measure]
  change _ = (P A).toReal • charFun ((gaussian c (t-s).toNNReal).map (WithLp.toLp 2)) u
  rw [gaussian_fourier hd,Real.coe_toNNReal _ (sub_nonneg.mpr ht),Complex.real_smul]
  refine Eq.trans ?_ (h.characteristic p hp hD hs ht hA (fun i j => u (i,j)))
  apply setIntegral_congr_fun (ℱ.le _ _ hA)
  intro x _
  simp [wave,Function.comp_apply,PiLp.inner_apply,Fintype.sum_prod_type,delta]
  exact (WithLp.measurable_toLp _ _).aemeasurable


theorem IncrementLaw.coordinate_of_meas (h : IncrementLaw P ℱ B c)
    (hm : ∀ ⦃t⦄, 0 ≤ t → ∀ i j, Measurable (B i j t)) (hs : 0 ≤ s) (ht : s ≤ t) (i j : Fin n) :
    HasLaw (fun x => B i j t x - B i j s x)
      (gaussianReal 0 (c (i,j) * (t-s).toNNReal)) P := by
  have hu : MeasurableSet[ℱ s.toNNReal] univ := by let _ := ℱ s.toNNReal; exact .univ
  have H := h hs ht hu
  rw [Measure.restrict_univ,measure_univ,one_smul] at H
  refine ⟨((hm (hs.trans ht) i j).sub (hm hs i j)).aemeasurable,?_⟩
  change P.map (Function.eval (i,j) ∘ delta B s t) = _
  rw [← Measure.map_map (measurable_pi_apply _) (show Measurable (delta B s t) from
    Measurable.of_eval fun i => (hm (hs.trans ht) i.1 i.2).sub (hm hs _ _)),H,gaussian,Measure.pi_map_eval]
  simp

theorem IncrementLaw.coordinate (h : IncrementLaw P ℱ B c)
    (b : Developed P ℱ U B) (hs : 0 ≤ s) (ht : s ≤ t) (i j : Fin n) :
    HasLaw (fun x => B i j t x - B i j s x)
      (gaussianReal 0 (c (i,j) * (t-s).toNNReal)) P :=
  h.coordinate_of_meas (fun _ ht => b.meas ht) hs ht i j

end FlagAreas.Driver
