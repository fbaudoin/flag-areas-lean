module

public import FlagAreas.Spectral.Orthogonal
public import FlagAreas.Berger.Existence

/-! Projection and Chapman–Kolmogorov on the closed simplex, including entrance points. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet

@[expose] public noncomputable section

namespace FlagAreas.Spectral

variable {n : ℕ} {u x y : Coord n} {a t : ℝ} {d i : ℕ}
variable {Q : ℝ → ProbabilityMeasure (Coord n)} {μ : Measure (Coord n)} {s : ℝ}

abbrev square (n : ℕ) := {z : Coord n | Simplex z} ×ˢ {z : Coord n | Simplex z}

theorem extend (ref : Reference μ) (hn : 0 < n) (hx : Simplex x)
    {f g : Coord n → ℝ} (hf : ContinuousOn f {z | Simplex z}) (hg : ContinuousOn g {z | Simplex z})
    (he : ∀ z, inside z → f z = g z) : f x = g x := by
  let S := {z : Coord n | inside z}
  have : (𝓝[S] x).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨z,hz,_,he⟩ := ref.near hn (0 : Coord n) hx (.of_forall fun _ => trivial) hε
    exact ⟨z,hz,by rwa [dist_comm]⟩
  have hs : S ⊆ {z | Simplex z} := fun _ hz => inside.simplex hz
  exact tendsto_nhds_unique_of_eventuallyEq ((hf x hx).mono hs) ((hg x hx).mono hs)
    (eventually_mem_nhdsWithin.mono he)

theorem integral_cont (ref : Reference μ) (hn : 0 < n) (u : Coord n)
    {F : Coord n × Coord n → ℝ} (hm : Measurable F) (hc : ContinuousOn F (square n)) :
    ContinuousOn (fun x => ∫ z, F (x,z) ∂law u μ) {z | Simplex z} := by
  have := ref.probability u hn
  obtain ⟨C,hC⟩ := (compact_simplex.prod compact_simplex).exists_bound_of_continuousOn hc
  refine continuousOn_of_dominated (bound := fun _ => C)
    (fun x _ => (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (fun x hx => (ref.law_inside u).mono fun z hz => hC (x,z) ⟨hx,hz.simplex⟩)
    (integrable_const _) ?_
  filter_upwards [ref.law_inside u] with z hz
  exact hc.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hx => ⟨hx,hz.simplex⟩)

theorem closed_projection (ref : Reference μ) (hn : 2 ≤ n) (u : Coord n)
    (hx : Simplex x) (hy : Simplex y) (i j : ℕ) :
    ∫ z, block u x z j * block u z y i ∂law u μ = if j = i then block u x y i else 0 := by
  have hn' : 0 < n := by omega
  have hc : Continuous (fun p : Coord n × Coord n => block u p.1 p.2 j * block u p.2 y i) :=
    (block_cont hn' continuous_const continuous_fst continuous_snd j).mul
      ((block_left u y hn' i).comp continuous_snd)
  apply extend ref hn' hx (integral_cont ref hn' u hc.measurable hc.continuousOn)
    (g := fun w => if j = i then block u w y i else 0)
  · split
    · exact (block_left u y hn' i).continuousOn
    · exact continuousOn_const
  intro z hz
  obtain ⟨Q,h⟩ := Berger.jacobi_exists hn hz u
  exact projection ref h hn' hz.simplex hy i j

theorem trans_meas (hn : 0 < n) (u : Coord n) (t : ℝ) :
    Measurable (fun p : Coord n × Coord n => transition u p.1 p.2 t) :=
  Measurable.tsum (fun i => (term_cont hn continuous_const continuous_fst continuous_snd
    continuous_const i).measurable)

theorem trans_cont (hn : 0 < n) (u : Coord n) (ht : 0 < t) :
    ContinuousOn (fun p : Coord n × Coord n => transition u p.1 p.2 t) (square n) := by
  intro p _
  exact transition_limit hn tendsto_const_nhds
    continuous_fst.continuousWithinAt continuous_snd.continuousWithinAt tendsto_const_nhds ht
    (eventually_mem_nhdsWithin.mono fun _ hz => hz.1)
    (eventually_mem_nhdsWithin.mono fun _ hz => hz.2)

theorem mass_one (ref : Reference μ) (hn : 2 ≤ n) (u : Coord n)
    (hx : Simplex x) (ht : 0 < t) : ∫ z, transition u x z t ∂law u μ = 1 := by
  have hn' : 0 < n := by omega
  apply extend ref hn' hx (integral_cont ref hn' u (trans_meas hn' u t) (trans_cont hn' u ht))
    (continuousOn_const (c := 1))
  intro z hz
  obtain ⟨Q,h⟩ := Berger.jacobi_exists hn hz u
  simpa using (integrate ref h hn' hz.simplex ht (fun _ => 1)).symm

theorem pair_cont (hn : 0 < n) (u : Coord n) (hy : Simplex y) (ht : 0 < t) (hs : 0 < s) :
    ContinuousOn (fun p : Coord n × Coord n => transition u p.1 p.2 t * transition u p.2 y s)
      (square n) :=
  (trans_cont hn u ht).mul ((trans_cont hn u hs).comp
    (continuous_snd.prodMk continuous_const).continuousOn (fun _ hp => ⟨hp.2,hy⟩))

theorem closed_semigroup (ref : Reference μ) (hn : 2 ≤ n) (u : Coord n)
    (hx : Simplex x) (hy : Simplex y) (ht : 0 < t) (hs : 0 < s) :
    ∫ z, transition u x z t * transition u z y s ∂law u μ = transition u x y (t+s) := by
  have hn' : 0 < n := by omega
  have hm := (trans_meas hn' u t).mul ((trans_meas hn' u s).comp
    ((measurable_snd (α := Coord n)).prodMk (measurable_const (a := y))))
  apply extend ref hn' hx (integral_cont ref hn' u hm (pair_cont hn' u hy ht hs))
    (g := fun w => transition u w y (t+s))
  · exact (trans_cont hn' u (add_pos ht hs)).comp (continuous_id.prodMk
      continuous_const).continuousOn (fun _ hw => ⟨hw,hy⟩)
  intro z hz
  obtain ⟨Q,h⟩ := Berger.jacobi_exists hn hz u
  exact semigroup ref h hn' hz.simplex hy ht hs

theorem transition_pos (hn : 2 ≤ n) (u : Coord n)
    (hx : Simplex x) (hy : Simplex y) (ht : 0 < t) : 0 < transition u x y t := by
  have hn' : 0 < n := by omega
  obtain ⟨μ,_,ref⟩ := reference_exists hn'
  have := ref.probability u hn'
  have hs : 0 < t/2 := by positivity
  let f (z : Coord n) := transition u x z (t/2) * transition u z y (t/2)
  have he : ∫ z, f z ∂law u μ = transition u x y t := by
    simpa [f] using closed_semigroup ref hn u hx hy hs hs
  have hp : ∀ᵐ z ∂law u μ, 0 < f z := by
    filter_upwards [ref.law_inside u] with z hz
    obtain ⟨Q,h⟩ := Berger.jacobi_exists hn hz u
    unfold f
    rw [transition_symm u x z,← expansion h hn' hz.simplex hx hs,← expansion h hn' hz.simplex hy hs]
    exact mul_pos (q_pos h hn' hz.simplex hs hx) (q_pos h hn' hz.simplex hs hy)
  have hi : Integrable f (law u μ) := by
    obtain ⟨C,hC⟩ := (compact_simplex.prod compact_simplex).exists_bound_of_continuousOn
      (pair_cont hn' u hy hs hs)
    have hm : Measurable f := ((trans_meas hn' u _).comp
      (measurable_const.prodMk measurable_id)).mul ((trans_meas hn' u _).comp
      (measurable_id.prodMk measurable_const))
    exact (integrable_const C).mono' hm.aestronglyMeasurable
      ((ref.law_inside u).mono fun z hz => hC (x,z) ⟨hx,hz.simplex⟩)
  rw [← he]
  apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ hz => hz.le) hi).mpr
  have hu : Function.support f =ᵐ[law u μ] univ := by
    filter_upwards [hp] with z hz
    simp [hz.ne']
  rw [measure_congr hu,measure_univ]
  exact zero_lt_one

end FlagAreas.Spectral
