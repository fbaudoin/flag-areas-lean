module

public import FlagAreas.Berger.Brownian

/-! Rotations commute with lifting the coordinate arguments. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}


open ProbabilityTheory

theorem increment_rotate {z : ℝ → ℂ} {a : ℝ → ℝ} {t : ℝ}
    (hc : ContinuousOn z (Ici 0)) (hn : ∀ s, 0 ≤ s → z s ≠ 0)
    (ha : Continuous a) (h0 : a 0 = 0) (ht : 0 ≤ t) :
    increment (fun s => cexp (↑(a s) * I) * z s) t = increment z t + a t := by
  obtain ⟨L,hL,_,he⟩ := log_lift hc hn
  let G (s : ℝ) := ↑(a s) * I + L s
  have H (s : ℝ) (hs : s ∈ Icc 0 t) : cexp (G s) = cexp (↑(a s) * I) * z s := by
    unfold G
    rw [Complex.exp_add,he s hs.1]
  rw [increment_eq ht (show Continuous G by unfold G; fun_prop).continuousOn H,
    increment_eq ht hL.continuousOn (fun s hs => he s hs.1)]
  simp [G,h0]
  ring

def liftTrace (z : ℝ≥0 → Row n) (t : ℝ≥0) : State n :=
  wind (fun r : ℝ => fun x : ℝ≥0 → Row n => x r.toNNReal) t z

theorem lift_meas : Measurable (liftTrace (n := n)) := by
  apply Measurable.of_eval
  intro t
  exact wind_measurable t fun s _ j => (measurable_pi_apply j).comp (measurable_pi_apply _)

variable {Ω Γ : Type*} {Z : ℝ → Ω → Row n} {B : ℝ≥0 → Γ → ℝ}

theorem lift_trace (Z : ℝ → Ω → Row n) (x : Ω) (t : ℝ≥0) :
    liftTrace (tracePath Z x) t = wind Z t x := by
  ext j
  change increment (fun s : ℝ => Z s.toNNReal x j) (max (t:ℝ) 0) =
    increment (fun s => Z s x j) (max (t:ℝ) 0)
  unfold increment
  congr 1
  funext N
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have H := grid_mem (le_max_right (t:ℝ) 0) (Nat.succ_le_of_lt hi')
  have K := grid_mem (le_max_right (t:ℝ) 0) hi'.le
  simp only [Real.coe_toNNReal _ H.1,Real.coe_toNNReal _ K.1]

theorem wind_rotate {x : Ω} {y : Γ}
    (hc : ContinuousOn (fun r => Z r x) (Ici 0)) (hn : ∀ r, 0 ≤ r → ∀ j, Z r x j ≠ 0)
    (hb : Continuous (fun t => B t y)) (h0 : B 0 y = 0) (d : ℝ) (t : ℝ≥0) (j : Fin n) :
    wind (rotate Z B d) t (x,y) j = wind Z t x j + B t y * d := by
  let a (s : ℝ) := B s.toNNReal y * d
  have ha : Continuous a := (hb.comp continuous_real_toNNReal).mul continuous_const
  have E := increment_rotate ((continuous_apply j).comp_continuousOn hc)
    (fun s hs => hn s hs j) ha (by simp [a,h0]) (show (0:ℝ) ≤ ↑t from t.val_nonneg)
  simp only [wind,rotate,Pi.smul_apply,smul_eq_mul,wave,WithLp.ofLp_toLp,
    max_eq_left (show (0:ℝ) ≤ ↑t from t.val_nonneg)]
  simpa only [a,Real.toNNReal_coe] using! E

def polarTrace (Z : ℝ → Ω → Row n) (x : Ω) (t : ℝ≥0) : Coord n × State n :=
  (massPath Z t x,wind Z t x)

def polarRead (z : ℝ≥0 → Row n) (t : ℝ≥0) : Coord n × State n :=
  (masses (z t),liftTrace z t)

theorem polarRead_meas : Measurable (polarRead (n := n)) := by
  apply Measurable.of_eval
  intro t
  exact (show Measurable (fun z : ℝ≥0 → Row n => masses (z t)) by
    unfold masses; fun_prop).prodMk ((measurable_pi_apply t).comp lift_meas)

theorem polar_eq (Z : ℝ → Ω → Row n) :
    polarTrace Z = polarRead ∘ tracePath Z := by
  funext x t
  simp only [Function.comp_apply,polarRead,lift_trace]
  rfl

theorem polar_law [MeasurableSpace Ω] [MeasurableSpace Γ] {W : ℝ → Γ → Row n}
    {P : Measure Ω} {Q : Measure Γ} (hp : Measurable (tracePath Z)) (hq : Measurable (tracePath W))
    (he : P.map (tracePath Z) = Q.map (tracePath W)) :
    P.map (polarTrace Z) = Q.map (polarTrace W) := by
  rw [polar_eq,polar_eq,← Measure.map_map polarRead_meas hp,
    ← Measure.map_map polarRead_meas hq,he]

def commonTrace (Z : ℝ → Ω → Row n) (B : ℝ≥0 → Γ → ℝ) (c : ℝ)
    (z : Ω × Γ) (t : ℝ≥0) : Coord n × State n :=
  (massPath Z t z.1,WithLp.toLp 2 fun j => wind Z t z.1 j + B t z.2 * c)

theorem common_eq {x : Ω} {y : Γ}
    (hc : ContinuousOn (fun r => Z r x) (Ici 0)) (hn : ∀ r, 0 ≤ r → ∀ j, Z r x j ≠ 0)
    (hb : Continuous (fun t => B t y)) (h0 : B 0 y = 0) (d : ℝ) :
    commonTrace Z B d (x,y) = polarTrace (rotate Z B d) (x,y) := by
  funext t
  apply Prod.ext
  · funext j
    simp [commonTrace,polarTrace,massPath,masses,rotate]
  · ext j
    exact (wind_rotate hc hn hb h0 d t j).symm

open ProbabilityTheory
variable [m : MeasurableSpace Ω] [k : MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ}
    {ℱ : Filtration ℝ≥0 m}
    {s t b c d : ℝ} {A : Set (Ω × Γ)}
variable {Ω' : Type*} [m' : MeasurableSpace Ω'] {R : Measure Ω'}
    [IsProbabilityMeasure R] {ℱ' : Filtration ℝ≥0 m'} {W : ℝ → Ω' → Row n}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem common_law (p : Diffusion b P ℱ Z) (q : Diffusion d R ℱ' W)
    (h : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t))
    (he : d^2 = b^2 + c^2) (hi : P.map (Z 0) = R.map (W 0))
    (hn : ∀ᵐ x ∂P, ∀ t, 0 ≤ t → ∀ j, Z t x j ≠ 0) :
    (P.prod Q).map (commonTrace Z B c) = R.map (polarTrace W) := by
  have H := p.toMoments.rotated h.toIsPreBrownianReal hm he
  refine Eq.trans (Measure.map_congr ?_) (polar_law H.trace_meas q.toMoments.trace_meas
    (rotation_law p q h.toIsPreBrownianReal hm he hi))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae p.paths,
    Measure.quasiMeasurePreserving_fst.ae hn,
    Measure.quasiMeasurePreserving_snd.ae h.cont,
    Measure.quasiMeasurePreserving_snd.ae h.eval_zero_ae_eq_zero] with z hz hn hc h0
  exact common_eq hz.1 hn hc h0 c

open Construction

/-- The round and unitary sphere processes have the same polar law after
adding a single independent Brownian motion to every round winding. -/
theorem round_representation (hn : 2 ≤ n) (z : Row n)
    (hz : OnSphere z) (hne : ∀ j, z j ≠ 0)
    (q : Diffusion (Real.sqrt 2) R ℱ' W) (hw : ∀ᵐ y ∂R, W 0 y = z) :
    ∃ (P : ProbabilityMeasure (Sample n))
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Sample n)))
      (Z : ℝ → Sample n → Row n) (B : ℝ≥0 → Noise → ℝ),
      Diffusion 1 P ℱ Z ∧ (∀ᵐ x ∂(P : Measure (Sample n)), Z 0 x = z) ∧
      IsBrownianReal B wiener ∧ (∀ t, Measurable (B t)) ∧
      ((P : Measure (Sample n)).prod wiener).map (commonTrace Z B 1) = R.map (polarTrace W) := by
  obtain ⟨P,ℱ,Z,p,hp,_⟩ := sphere_diffusion hn 1 z hz hne
  obtain ⟨B,h,hm,_⟩ := brownian_exists
  have ha := hp.mono fun _ hx => hx.1
  refine ⟨P,ℱ,Z,B,p,ha,h,hm,common_law p q h hm ?_ ?_ ?_⟩
  · rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  · rw [Measure.map_congr (show Z 0 =ᵐ[(P : Measure (Sample n))] fun _ => z from ha),
      Measure.map_congr (show W 0 =ᵐ[R] fun _ => z from hw)]
    simp
  · exact hp.mono fun _ hx t ht j => (hx.2.2 t ht j).1

end FlagAreas.Berger
