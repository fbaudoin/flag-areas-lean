module

public import FlagAreas.StrongRadial.Realize

/-! Transport of the radial equation along a common input law. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongRadial

open ProbabilityTheory
open SkewProduct (together)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t : ℝ} [IsProbabilityMeasure P] {c : Rates n}

variable {Γ : Type*} [m' : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 m'} {Y : Noise n Γ} {V : Γ → Coord n}
    {f : ℝ → Input n → Coord n}

open Construction.Dyadic (sample_bounds)


def coordinate (n : ℕ) : Noise n (Input n) := fun i j s z => z.2 s.toNNReal (i,j)

theorem coordinate_meas (i j : Fin n) (s : ℝ) :
    Measurable (coordinate n i j s) :=
  (measurable_pi_apply (i,j)).comp ((measurable_pi_apply s.toNNReal).comp measurable_snd)

theorem update_meas (hf : ∀ s, Measurable (f s)) (k : Fin n) (M : Mesh t) (N : ℕ) :
    Measurable (update (run f) (coordinate n) k M N) := by
  unfold update Strong.sum left
  apply Measurable.add
  · apply Finset.measurable_fun_sum
    intro i _
    apply Finset.measurable_fun_sum
    intro j _
    apply Finset.measurable_fun_sum
    intro l _
    have hc : Continuous (sigma k i j) := by
      unfold sigma radialNoise edge
      split_ifs <;> fun_prop
    exact (hc.measurable.comp (run_meas hf _)).mul
      ((coordinate_meas i j _).sub (coordinate_meas i j _))
  · apply Finset.measurable_fun_sum
    intro l _
    exact ((drift_cont k).measurable.comp (run_meas hf _)).mul_const _

omit m in
theorem eval_update {x : Ω} {W : Ω → Coord n}
    (h : ∀ s, 0 ≤ s → X s x = motion f W B s x)
    (k : Fin n) (ht : 0 ≤ t) (M : Mesh t) (N : ℕ) :
    update X B k M N x = update (run f) (coordinate n) k M N (input W B x) := by
  unfold update
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => ?_
    dsimp only
    rw [h _ (M.nonneg ht N _)]
    by_cases hij : i < j
    · simp only [coordinate,input,hij,↓reduceIte,Real.coe_toNNReal _ (M.nonneg ht N _)]
      rfl
    simp only [sigma,hij,↓reduceIte,zero_mul]
  · refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only
    rw [h _ (M.nonneg ht N _)]
    rfl

theorem realize (p : Solution P ℱ X B c) (hf : ∀ s, Measurable (f s)) (e : Reads P X B f)
    (hv : Measurable[𝒢 0] V) (y : Brownian Q 𝒢 Y c) (h : Matching P X B Q V Y) :
    Solution Q 𝒢 (motion f V Y) Y c := by
  refine ⟨y,?_,?_,regular p hf e hv y h,?_⟩
  · intro s hs
    have H := (run_meas hf s).comp (cut_input hv y s.toNNReal)
    have E : run f s ∘ stop s.toNNReal ∘ input V Y = motion f V Y s :=
      funext fun x => run_stop f hs (input V Y x)
    rwa [← E]
  · exact fun _ _ _ _ => ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  intro k t ht M
  let F := update (run f) (coordinate n) k M
  let G := fun z => run f t z k - run f 0 z k
  have hg : Measurable G := ((measurable_pi_apply k).comp (run_meas hf _)).sub
    ((measurable_pi_apply k).comp (run_meas hf _))
  have H : TendstoInMeasure P (fun i => F i ∘ input (X 0) B) atTop (G ∘ input (X 0) B) := by
    refine TendstoInMeasure.congr (fun i => ?_) ?_ (p.equation k t ht M)
    · exact (e.eq p).mono fun _ hx => eval_update hx k ht M i
    · filter_upwards [e.eq p] with x hx
      rw [hx t ht,hx 0 le_rfl]
      rfl
  have K := Strong.transfer (input_meas p.initial_meas p.brownian) (input_meas hv y) h
    (update_meas hf k M) hg H
  refine TendstoInMeasure.congr (fun i => ae_of_all _ fun x => ?_) (EventuallyEq.rfl) K
  exact (eval_update (X := motion f V Y) (fun _ _ => rfl) k ht M i).symm

theorem on_space (p : Solution P ℱ X B c)
    (hv : Measurable[𝒢 0] V) (y : Brownian Q 𝒢 Y c)
    (init : Q.map V = P.map (X 0)) :
    ∃ Z, Solution Q 𝒢 Z Y c ∧ Z 0 =ᵐ[Q] V ∧
      Q.map (fun x (t : ℝ≥0) => Z t x) = P.map (fun x (t : ℝ≥0) => X t x) := by
  obtain ⟨f,hf,e⟩ := solution_map p
  change Reads P X B f at e
  have h := matching p hv y init
  refine ⟨_,realize p hf e hv y h,starts p hf e hv y h,?_⟩
  let F := fun (z : Input n) (t : ℝ≥0) => run f t z
  have mf : Measurable F := Measurable.of_eval fun t => run_meas hf t
  have H := congrArg (Measure.map F) (show Q.map _ = P.map _ from h)
  rw [Measure.map_map mf (input_meas hv y),Measure.map_map mf (input_meas p.initial_meas p.brownian)] at H
  refine H.trans (Measure.map_congr ?_)
  filter_upwards [e.eq p] with x hx
  exact funext fun t => (hx t t.coe_nonneg).symm

end FlagAreas.StrongRadial
