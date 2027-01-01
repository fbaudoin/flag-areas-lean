module

public import FlagAreas.Bundle.Random

/-! A deterministic left translation places almost every starting frame in the pivot chart. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Bundle

variable {n : ℕ} {r : Fin n}
variable {A B D : Mat n} {U : Frame n}

open Complex
open MeasureTheory Driver Area
open scoped NNReal Matrix.Norms.Operator

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Frame n} {Y : Noise n Ω}
    {t : ℝ} {M : Mesh t}

open FlagAreas.Normal FlagAreas.Symmetry FlagAreas.SkewProduct FlagAreas.PathArea
open ProbabilityTheory

variable {Γ : Type*} [b : MeasurableSpace Γ] {Q : Measure Γ} {𝒢 : Filtration ℝ≥0 b}
    {Z : ℝ → Γ → Frame n} {V : Frame n} {a : Selection n}
    {W : ℝ≥0 → Berger.Noise → ℝ}
open Mixture Construction
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {μ : Measure (Frame n)} [IsProbabilityMeasure μ]

theorem generic (p : ContinuousFrame P ℱ X) (r : Fin n) :
    ∃ V : Frame n, ∀ᵐ ω ∂P, InChart (V * X 0 ω) r := by
  have H (M : Frame n) : ∀ᵐ V ∂Normal.haar n, InChart (V * M) r := by
    have e : (Normal.haar n).map (fun V => flag (V * M)) = Normal.volume n := by
      change (Normal.haar n).map (flag ∘ (· * M)) = _
      rw [← Measure.map_map (flag_measurable n) (measurable_mul_const M),
        Measure.IsMulRightInvariant.map_mul_right_eq_self]
      rfl
    have K := volume_inside r
    rw [← e] at K
    filter_upwards [ae_of_ae_map ((flag_measurable n).comp
      (measurable_mul_const M)).aemeasurable K] with V hv j hj
    have g := hv j
    simp [flag_weights,weights,hj] at g
  have K : ∀ᵐ V ∂Normal.haar n, ∀ᵐ ω ∂P, InChart (V * X 0 ω) r := by
    apply (Measure.ae_ae_comm ?_).mpr
    · exact .of_forall fun ω => H (X 0 ω)
    exact (measurable_fst.mul ((Normal.observed p le_rfl).comp measurable_snd))
      (Mixture.chart_event r)
  exact K.exists

theorem translate_solution (V : Frame n) (hp : MatrixProblem direction P ℱ X)
    (h : Solution P ℱ X Y 1 n) : Solution P ℱ (Mixture.shifted V X) Y 1 n := by
  have H : Developed P ℱ (Mixture.shifted V X) Y := by
    intro i j
    refine ⟨(h.recover i j).1,?_⟩
    intro T ht M
    have he (A B : Frame n) : (↑(V*A) : Mat n)ᴴ * (↑(V*B) : Mat n) =
        (A : Mat n)ᴴ * (B : Mat n) := by
      have hv : (V : Mat n)ᴴ * (V : Mat n) = 1 := Matrix.mem_unitaryGroup_iff'.mp V.property
      change ((V : Mat n) * (A : Mat n))ᴴ * ((V : Mat n) * (B : Mat n)) = _
      rw [conjTranspose_mul,mul_assoc,← mul_assoc (V : Mat n)ᴴ,hv,one_mul]
    have eq : meshSum (view (Driver.increment (direction i j))) (Mixture.shifted V X) M =
        meshSum (view (Driver.increment (direction i j))) X M := by
      funext N x
      simp only [meshSum,increments,view,Driver.increment,Mixture.shifted,he]
    rw [eq]
    exact (h.recover i j).2 _ ht M
  have p := shifted_cont V h.continuous
  exact ⟨p,h.drivers,H,H.ito p (shifted_problem V hp) direction_skew (full_correction n)⟩

theorem independence (hn : 2 ≤ n) (hp : MatrixProblem direction P ℱ X)
    (h : Solution P ℱ X Y 1 n) : IndepFun (flagPath X) (signal Y) P := by
  let r : Fin n := ⟨0,by omega⟩
  obtain ⟨V,hV⟩ := generic h.continuous r
  let Z := Mixture.shifted V X
  have b := translate_solution V hp h
  obtain ⟨W,hw,hm,_⟩ := Berger.brownian_exists
  have K := product_law hn (shifted_problem V hp) b hV hw hm
  have hf := flagPath_meas b.continuous
  have hg := signal_meas h.recover
  have hi : IndepFun (flagPath Z) (signal Y) P := by
    apply (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mpr
    have H := congrArg (Measure.map Prod.snd) K
    rw [Measure.map_map measurable_snd (hf.prodMk hg),Measure.map_snd_prod,
      Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ,one_smul] at H
    exact K.trans (congrArg (Measure.prod (P.map (flagPath Z))) H.symm)
  let f (z : ℝ≥0 → FullFlag n) (s : ℝ≥0) := act V⁻¹ (z s)
  have he : flagPath X = f ∘ flagPath Z := by
    funext x t
    change flag (X t x) = act V⁻¹ (flag (V * X t x))
    rw [← act_flag,act_inv]
  rw [he]
  have H : Measurable f := Measurable.of_eval fun t =>
    (act_meas V⁻¹).comp (measurable_pi_apply t)
  exact hi.comp H measurable_id

end FlagAreas.Bundle
