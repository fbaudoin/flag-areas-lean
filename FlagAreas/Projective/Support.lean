module

public import FlagAreas.Projective.Column
public import FlagAreas.TwoPoint.Flag
public import FlagAreas.Simplex.Support

/-! Full support of the pivot distribution under arbitrary starting laws. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Projective

variable {n : ℕ} {r : Fin n} {U : Frame n} {A D : Mat n}

open MeasureTheory FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Area FlagAreas.Construction
open scoped FlagAreas.Normal

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → FullFlag n} {t : ℝ}
    {Y : ℝ → Ω → Frame n} [IsProbabilityMeasure P]

open FlagAreas.Mixture

theorem matrix_near (hn : 2 ≤ n) (p : ContinuousFrame P ℱ Y)
    (hp : MatrixProblem horizontalDir P ℱ Y) (hi : ∀ᵐ ω ∂P, InChart (Y 0 ω) r)
    (ht : 0 < t) {E : Set (Coord n)} (he : MeasurableSet E)
    (h : ∀ᵐ ω ∂P, weights (Y t ω) r ∈ E)
    {z : Coord n} (hz : Simplex z) {ε : ℝ} (hε : 0 < ε) :
    ∃ y, inside y ∧ y ∈ E ∧ dist y z < ε := by
  have : NeZero n := ⟨by omega⟩
  let μ := P.map (Y 0)
  have hm := Normal.observed p le_rfl
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hv : ∀ᵐ V ∂μ, InChart V r :=
    (ae_map_iff hm.aemeasurable (Mixture.chart_event r)).mpr hi
  obtain ⟨Q,W,q,i,hq,hc⟩ := matrix_solution_continuous (1 : Frame n) horizontalDir_skew
  have g := motion_cont μ q
  have H := TwoPoint.data_law p hp g (motion_problem μ q hq hc) (motion_initial i).symm r ht.le
  have hy : ∀ᵐ w ∂P.map (TwoPoint.data r Y t), w.1.2 ∈ E :=
    (ae_map_iff (TwoPoint.data_meas p r ht.le).aemeasurable (measurable_fst.snd he)).mpr h
  rw [H] at hy
  have K : ∀ᵐ w ∂μ.prod (Q : Measure _), weights (motion W t w) r ∈ E :=
    ae_of_ae_map (TwoPoint.data_meas g r ht.le).aemeasurable hy
  obtain ⟨V,hV,h'⟩ := (hv.and (Measure.ae_ae_of_ae_prod K)).exists
  have init : ∀ᵐ x ∂(Q : Measure _), Mixture.shifted V W 0 x = V :=
    i.mono fun _ hx => by simp [Mixture.shifted,hx]
  have J := (Dirichlet.matrix_formula (shifted_problem V hq)
    (fun X => horizontal_data X r) hn hV (shifted_cont V q) init 0).1
  have hx : inside (weights V r) := ⟨weight_pos _ _ hV,weights_sum _ _⟩
  exact law_near J (by omega) hx.simplex ht hz (p := fun v => v ∈ E)
    ((ae_map_iff (TwoPoint.masses_meas (shifted_cont V q) r ht.le).aemeasurable he).mpr h') hε

theorem near (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (hi : ∀ᵐ x ∂P, X 0 x ∈ Normal.interior r)
    (ht : 0 < t) {E : Set (Coord n)} (he : MeasurableSet E)
    (h : ∀ᵐ ω ∂P, (X t ω).weights r ∈ E)
    {z : Coord n} (hz : Simplex z) {ε : ℝ} (hε : 0 < ε) :
    ∃ y, inside y ∧ y ∈ E ∧ dist y z < ε := by
  obtain ⟨a,q⟩ := Immersion.reconstruct hn p hi
  refine matrix_near hn q.cont q.problem (q.initial.mono fun _ hx => hx.1) ht he ?_ hz hε
  filter_upwards [h,q.projection] with x hx hq
  rw [← (hq t ht.le).2.1,projection,flag_weights] at hx
  exact hx


theorem full_support (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X)
    (ht : 0 < t) (r : Fin n) {z : Coord n} (hz : Simplex z) {ε : ℝ} (hε : 0 < ε) :
    0 < P {x | dist ((X t x).weights r) z < ε} := by
  let s : ℝ≥0 := ⟨t/2,by positivity⟩
  have hs : 0 < (s:ℝ) := half_pos ht
  have h : ∀ᵐ x ∂P, Normal.after s X 0 x ∈ Normal.interior r := by
    filter_upwards [p.entrance] with x hx
    simpa only [Normal.after,add_zero] using hx s hs r
  by_contra! hle
  have H : ∀ᵐ x ∂P, (Normal.after s X s x).weights r ∈ {y | ε ≤ dist y z} := by
    simp only [Normal.after,show (s:ℝ) + s = t from add_halves t,mem_ofPred_eq,ae_iff,not_le]
    exact le_antisymm hle bot_le
  obtain ⟨y,_,hy,he⟩ := near hn (p.restart s) h hs
    (measurableSet_le measurable_const (measurable_id.dist measurable_const)) H hz hε
  exact he.not_ge hy

theorem large (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X) (ht : 0 < t) (r j : Fin n) :
    0 < P {x | 1/2 < (X t x).weights r j} := by
  let z : Coord n := fun i => if i = j then 1 else 0
  have hz : Simplex z := by
    constructor
    · intro i
      unfold z
      split <;> simp
    simp [z]
  refine (full_support hn p ht r hz (by norm_num : (0:ℝ) < 1/2)).trans_le
    (measure_mono fun x hx => ?_)
  have H := (dist_le_pi_dist (X t x |>.weights r) z j).trans_lt hx
  rw [Real.dist_eq,show z j = 1 by simp [z],abs_lt] at H
  exact show 1/2 < (X t x).weights r j by linarith


open ProbabilityTheory

theorem dependent_weights (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X) (ht : 0 < t)
    (r : Fin n) {i j : Fin n} (hij : i ≠ j) :
    ¬ IndepFun (fun x => (X t x).weights r i) (fun x => (X t x).weights r j) P := by
  intro h
  have E := indepFun_iff_measure_inter_preimage_eq_mul.mp h (Ioi (1/2)) (Ioi (1/2))
    measurableSet_Ioi measurableSet_Ioi
  have H := mul_ne_zero (large hn p ht r i).ne' (large hn p ht r j).ne'
  have he : {x | 1/2 < (X t x).weights r i} ∩ {x | 1/2 < (X t x).weights r j} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨V,hV⟩ := flag_surjective (X t x)
    simp only [← hV,flag_weights,mem_inter_iff,mem_ofPred_eq] at hx
    have H' := Finset.sum_le_sum_of_subset_of_nonneg
      (f := weights V r) (Finset.subset_univ ({i,j} : Finset (Fin n)))
      (fun k _ _ => (weights_mem V r k).1)
    rw [weights_sum,Finset.sum_pair hij] at H'
    linarith
  exact H (E.symm.trans (congrArg P he |>.trans measure_empty))

theorem radial (h : ∀ j, 0 < (flag U).weights r j) (j : Fin n) :
    (flag U).weights r j =
      1 / (1 + ∑ k ∈ Finset.univ.erase r, ‖(flag U).chart r k j‖^2) := by
  rw [flag_weights,flag_chart]
  have hi : InChart U r := by
    intro k hk
    have E := h k
    simp [flag_weights,weights,hk] at E
  exact weight_radius U r hi j

theorem dependent (hn : 2 ≤ n) (p : Normal.Diffusion P ℱ X) (ht : 0 < t)
    (r : Fin n) {i j : Fin n} (hij : i ≠ j) :
    ¬ IndepFun (col X r i t) (col X r j t) P := by
  intro h
  let g (z : Row n) := 1 / (1 + ∑ k ∈ Finset.univ.erase r, ‖z k‖^2)
  have hg : Measurable g := by unfold g; fun_prop
  have H (k) : g ∘ col X r k t =ᵐ[P] fun x => (X t x).weights r k := by
    filter_upwards [p.entrance] with x hx
    have K := hx t ht r
    obtain ⟨V,hV⟩ := flag_surjective (X t x)
    rw [← hV] at K
    change g (fun l => (X t x).chart r l k) = _
    rw [← hV]
    exact (radial K k).symm
  exact dependent_weights hn p ht r hij ((h.comp hg hg).congr (H i) (H j))

end FlagAreas.Projective
