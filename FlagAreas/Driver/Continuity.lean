module

public import FlagAreas.Driver.Distribution

/-! Continuous versions recovered by sampling from the past. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Driver

variable {n : ℕ} {S Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {D : Directions n}
    {s t T : ℝ} {A : Set Ω} {M : Mesh T}
    {f : Mat n × Mat n → ℝ} {a : ℝ} {N j : ℕ}

open ProbabilityTheory Construction Construction.Dyadic

variable {B : Noise n Ω} {c : Rates n} [IsProbabilityMeasure P]

theorem IncrementLaw.fourth_of_meas (h : IncrementLaw P ℱ B c)
    (hm : ∀ ⦃t⦄, 0 ≤ t → ∀ i j, Measurable (B i j t)) (i j : Fin n) :
    Fourth P (B i j) (Berger.gaussFourth * (c (i,j) : ℝ)^2) := by
  constructor
  · exact mul_nonneg (integral_nonneg fun _ => by positivity) (sq_nonneg _)
  · exact fun _ ht => hm ht i j
  · intro s t hs ht
    have H := h.coordinate_of_meas hm hs ht i j
    have hi : Integrable (fun x : ℝ => ‖x‖^4)
        (gaussianReal 0 (c (i,j) * (t-s).toNNReal)) :=
      (memLp_id_gaussianReal' _ (by simp : (↑(4:ℕ) : ENNReal) ≠ ⊤)).integrable_norm_pow
        (p := 4) (by decide)
    erw [← H.map_eq] at hi
    simp only [dist_comm (B i j s _),dist_eq_norm]
    exact (integrable_map_measure (by fun_prop) H.aemeasurable).mp hi
  · intro s t hs ht
    have H := (h.coordinate_of_meas hm hs ht i j).integral_comp (f := fun x : ℝ => ‖x‖^4) (by fun_prop)
    simp only [dist_comm (B i j s _),dist_eq_norm]
    refine le_of_eq (H.trans ?_)
    rw [Berger.gaussian_fourth,NNReal.coe_mul,Real.coe_toNNReal _ (sub_nonneg.mpr ht),
      mul_pow,mul_assoc]

theorem IncrementLaw.fourth (h : IncrementLaw P ℱ B c)
    (b : Developed P ℱ U B) (i j : Fin n) :
    Fourth P (B i j) (Berger.gaussFourth * (c (i,j) : ℝ)^2) :=
  h.fourth_of_meas (fun _ ht => b.meas ht) i j

def pastLimit (X : ℝ → Ω → ℝ) (t : ℝ) (x : Ω) :=
  limsup (fun k => X (sample k t) x) atTop

theorem regular {X : ℝ → Ω → ℝ} {C : ℝ} (h : Fourth P X C) :
    (∀ᵐ x ∂P, ContinuousOn (fun t => pastLimit X t x) (Ici 0)) ∧
    ∀ t, 0 ≤ t → X t =ᵐ[P] pastLimit X t := by
  constructor
  · filter_upwards [h.good] with x hx
    exact hx.continuous.congr fun t _ => (hx.limit t).limsup_eq
  intro t ht
  apply tendstoInMeasure_ae_unique (h.samples ht)
  apply tendstoInMeasure_of_tendsto_ae
    (fun k => (h.obs _ (sample_bounds k ht).1.1).aestronglyMeasurable)
  filter_upwards [h.good] with x hx
  unfold pastLimit
  rw [(hx.limit t).limsup_eq]
  exact hx.limit t

theorem Integral.start {X : ℝ → Ω → ℝ} (h : Integral P ℱ U f X)
    (hz : ∀ V : Frame n, f (V,V) = 0) : ∀ᵐ x ∂P, X 0 x = 0 := by
  apply tendstoInMeasure_ae_unique (h.2 0 le_rfl (Mesh.uniform 0))
    (h := fun _ => 0)
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε he
  simp [meshSum,increments,view,Mesh.uniform,grid,hz,he.not_ge]


theorem Integral.past {X : ℝ → Ω → ℝ} {C : ℝ} (h : Integral P ℱ U f X)
    (k : Fourth P X C) : Integral P ℱ U f (pastLimit X) := by
  constructor
  · intro t ht
    apply Measurable.limsup
    intro i
    have H := (sample_bounds i ht).1
    exact (h.1 _ H.1).mono (ℱ.mono (Real.toNNReal_mono H.2)) le_rfl
  exact fun t ht M => (h.2 _ ht M).congr_right ((regular k).2 t ht)

structure Brownian (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (B : Noise n Ω)
    (c : Rates n) : Prop where
  adapted : ∀ i j t, 0 ≤ t → Measurable[ℱ t.toNNReal] (B i j t)
  paths : ∀ᵐ x ∂P, ∀ i j, B i j 0 x = 0 ∧ ContinuousOn (fun t => B i j t x) (Ici 0)
  law : IncrementLaw P ℱ B c

theorem brownian_exists (p : ContinuousFrame P ℱ U) (hp : MatrixProblem D P ℱ U)
    (hD : ∀ i j, Skew (D i j)) (hd : Diagonal D c) :
    ∃ B, Developed P ℱ U B ∧ Brownian P ℱ B c := by
  obtain ⟨X,h⟩ := developed_exists p hp
  have H := h.law p hp hD hd
  let B i j := pastLimit (X i j)
  have b : Developed P ℱ U B := fun i j => (h i j).past (H.fourth h i j)
  refine ⟨B,b,fun i j => (b i j).1,?_,b.law p hp hD hd⟩
  apply ae_all_iff.mpr; intro i
  apply ae_all_iff.mpr; intro j
  exact ((b i j).start (increment_zero _)).and (regular (H.fourth h i j)).1

end FlagAreas.Driver
