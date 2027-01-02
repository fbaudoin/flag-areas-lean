module

public import FlagAreas.StrongAngle.Sums

/-! Adapted angular reconstruction from dyadic samples. -/

open Filter Topology MeasureTheory Set FlagAreas.Geometry FlagAreas.Area FlagAreas.Driver
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.StrongAngle

open ProbabilityTheory
open SkewProduct (together)
variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {X : ℝ → Ω → Coord n} {B : Noise n Ω}
    {s t : ℝ} [IsProbabilityMeasure P] {c : Rates n}

open StrongRadial (History lower)
variable {Γ : Type*} [m' : MeasurableSpace Γ] {Q : Measure Γ} [IsProbabilityMeasure Q]
    {𝒢 : Filtration ℝ≥0 m'} {Y : Noise n Γ} {Z : ℝ → Γ → Coord n}
    {A : ℝ → Ω → State n} {D : ℝ → Γ → State n}

open Construction Construction.Dyadic
open PathArea (Selection Regular regular_of_continuous version_eq measurable_regular measurable_version)


def raw (a : Selection n) (t : ℝ) (z : Data n) : State n :=
  WithLp.toLp 2 (fun j => limUnder atTop (fun k => sums j (Mesh.uniform t) (a t j k) z))

def angle (a : Selection n) (t : ℝ) (z : Data n) : State n :=
  version (fun u => raw a u z) (max t 0)

theorem raw_meas (a : Selection n) (t : ℝ) : Measurable (raw a t) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp
  apply Measurable.of_eval
  intro j
  exact (StronglyMeasurable.limUnder (l := atTop) fun k =>
    (sums_meas j (Mesh.uniform t) (a t j k)).stronglyMeasurable).measurable

theorem angle_meas (a : Selection n) (t : ℝ) : Measurable (angle a t) :=
  measurable_version (X := raw a) (fun u _ => raw_meas a u) (le_max_right t 0)

def stop (T : ℝ≥0) (z : Data n) : Data n :=
  (fun t => z.1 (min t T),fun t => z.2 (min t T))

theorem raw_stop (a : Selection n) {T : ℝ≥0} (hs : 0 ≤ s) (ht : s ≤ T) (z : Data n) :
    raw a s (stop T z) = raw a s z := by
  have H (j : Fin n) (N : ℕ) : sums j (Mesh.uniform s) N (stop T z) =
      sums j (Mesh.uniform s) N z := by
    let M := Mesh.uniform s
    have e (k : ℕ) (hk : k ≤ M.size N) :
        min (M.time N k).toNNReal T = (M.time N k).toNNReal :=
      min_eq_left (by
        have h := Real.toNNReal_mono ((M.mem hs hk).2.trans ht)
        rwa [Real.toNNReal_coe] at h)
    unfold sums
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun k hk => ?_
    have h := Finset.mem_range.mp hk
    simp only [stop]
    rw [e _ h.le,e _ h]
  simp only [raw,H]

theorem angle_stop (a : Selection n) (T : ℝ≥0) (z : Data n) :
    angle a T (stop T z) = angle a T z := by
  simp only [angle,version,max_eq_left T.coe_nonneg]
  congr 1
  funext k
  exact raw_stop a (sample_bounds k T.coe_nonneg).1.1 (sample_bounds k T.coe_nonneg).1.2 z

omit [IsProbabilityMeasure P] in
theorem adapted (a : Selection n) (p : StrongRadial.Solution P ℱ X B c) (T : ℝ≥0) :
    Measurable[ℱ T] (angle a T ∘ pack X B) := by
  have mx (s : ℝ≥0) : Measurable[ℱ T] (X (min s T)) := by
    have H := p.seen _ (min s T).coe_nonneg
    rw [Real.toNNReal_coe] at H
    exact H.mono (ℱ.mono (min_le_right _ _)) le_rfl
  have mb (s : ℝ≥0) : Measurable[ℱ T] (Strong.values B (min s T)) := by
    have H := Strong.current p.brownian (min s T).coe_nonneg
    rw [Real.toNNReal_coe] at H
    exact H.mono (ℱ.mono (min_le_right _ _)) le_rfl
  have hm : Measurable[ℱ T] (stop T ∘ pack X B) := by
    let _ := ℱ T
    exact (Measurable.of_eval mx).prodMk (mask_meas.comp (Measurable.of_eval mb))
  have e : angle a T ∘ (stop T ∘ pack X B) = angle a T ∘ pack X B :=
    funext fun _ => angle_stop a T _
  rw [← e]
  exact (angle_meas a T).comp hm

omit [IsProbabilityMeasure P] in
theorem select (h : Equation P ℱ X B A) :
    ∃ a : Selection n, ∀ᵐ x ∂P, Regular (fun t => raw a t (pack X B x)) ∧
      ∀ t, 0 ≤ t → angle a t (pack X B x) = A t x := by
  have H (t : ℝ) (j : Fin n) : ∃ f : ℕ → ℕ, 0 ≤ t →
      ∀ᵐ x ∂P, Tendsto (fun k => sums j (Mesh.uniform t) (f k) (pack X B x))
        atTop (𝓝 (A t x j)) := by
    by_cases ht : 0 ≤ t
    · obtain ⟨f,_,hf⟩ := (h.angular j t ht (Mesh.uniform t)).exists_seq_tendsto_ae
      exact ⟨f,fun _ => hf⟩
    exact ⟨id,fun he => (ht he).elim⟩
  choose a ha using H
  refine ⟨a,?_⟩
  have he (k i : ℕ) :
      ∀ᵐ x ∂P, raw a (point k i) (pack X B x) = A (point k i) x := by
    have ht : 0 ≤ point k i := by unfold Construction.Dyadic.point; positivity
    filter_upwards [ae_all_iff.mpr (fun j => ha _ j ht)] with x hx
    ext j
    exact (hx j).limUnder_eq
  filter_upwards [h.paths,ae_all_iff.mpr (fun k => ae_all_iff.mpr (he k))] with x hx hy
  refine ⟨regular_of_continuous hx hy, fun t ht => ?_⟩
  rw [angle,max_eq_left ht]
  exact version_eq hx hy ht


theorem transfer_sum (p : StrongRadial.Solution P ℱ X B c) (q : StrongRadial.Solution Q 𝒢 Z Y c)
    (H : Q.map (pack Z Y) = P.map (pack X B)) (h : Equation P ℱ X B A)
    {F : Data n → State n} (hm : Measurable F) (e : ∀ᵐ x ∂P, F (pack X B x) = A t x)
    (k : Fin n) (ht : 0 ≤ t) (M : Mesh t) :
    TendstoInMeasure Q (fun N => sums k M N ∘ pack Z Y) atTop (fun x => (F ∘ pack Z Y) x k) := by
  have K : TendstoInMeasure P (fun N => sums k M N ∘ pack X B) atTop
      ((fun z => F z k) ∘ pack X B) := by
    refine (h.angular k t ht M).congr_right ?_
    filter_upwards [e] with x hx
    simp only [Function.comp_apply,hx]
  have R := Strong.transfer (G := fun z => F z k) (pack_meas p) (pack_meas q) H (sums_meas k M)
    ((PiLp.continuous_apply 2 _ k).measurable.comp hm) K
  exact R.congr_right (ae_of_all _ fun _ => rfl)


theorem transfer (p : StrongRadial.Solution P ℱ X B c) (q : StrongRadial.Solution Q 𝒢 Z Y c)
    (init : Q.map (Z 0) = P.map (X 0)) (h : Equation P ℱ X B A) :
    ∃ a : Selection n, Equation Q 𝒢 Z Y (fun t => angle a t ∘ pack Z Y) ∧
      ∀ᵐ x ∂P, ∀ t, 0 ≤ t → angle a t (pack X B x) = A t x := by
  obtain ⟨a,ha⟩ := select h
  have H := pack_law p q init
  refine ⟨a,⟨adapted a q,?_,?_⟩,ha.mono fun _ hx => hx.2⟩
  · have K : ∀ᵐ z ∂Q.map (pack Z Y), Regular (fun t => raw a t z) := by
      rw [H,ae_map_iff (pack_meas p).aemeasurable
        (measurable_regular (X := raw a) (fun u _ => raw_meas a u))]
      exact ha.mono fun _ hx => hx.1
    filter_upwards [ae_of_ae_map (pack_meas q).aemeasurable K] with x hx
    exact hx.continuous.congr fun t ht => by
      simp only [Function.comp_apply,angle,max_eq_left (show 0 ≤ t from ht)]
  intro k t ht M
  exact transfer_sum p q H h (angle_meas a t) (ha.mono fun _ hx => hx.2 t ht) k ht M

omit [IsProbabilityMeasure P] in
theorem unique {C : ℝ → Ω → State n} (h : Equation P ℱ X B A) (g : Equation P ℱ X B C) :
    ∀ᵐ x ∂P, ∀ t, 0 ≤ t → A t x = C t x := by
  have H (k j : ℕ) : ∀ᵐ x ∂P, A (point k j) x = C (point k j) x := by
    have ht : 0 ≤ point k j := by unfold Construction.Dyadic.point; positivity
    filter_upwards [ae_all_iff.mpr fun i => tendstoInMeasure_ae_unique
      (h.angular i _ ht (Mesh.uniform _)) (g.angular i _ ht (Mesh.uniform _))] with x hx
    exact PiLp.ext hx
  filter_upwards [h.paths,g.paths,ae_all_iff.mpr fun k => ae_all_iff.mpr (H k)] with x hx hy he t ht
  have hs : Tendsto (fun k => sample k t) atTop (𝓝[Ici 0] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨sample_limit ht,.of_forall fun k => (sample_bounds k ht).1.1⟩
  apply tendsto_nhds_unique ((hx t ht).tendsto.comp hs)
  exact ((hy t ht).tendsto.comp hs).congr fun k => (he k (idx k t)).symm

end FlagAreas.StrongAngle
