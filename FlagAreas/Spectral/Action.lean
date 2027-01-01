module

public import FlagAreas.Spectral.Continuity

/-! The Jacobi transition operator acts diagonally on the degree blocks. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet

@[expose] public noncomputable section

namespace FlagAreas.Spectral

variable {n : ℕ} {u x y : Coord n} {a t : ℝ} {d i : ℕ}
variable {Q : ℝ → ProbabilityMeasure (Coord n)} {μ : Measure (Coord n)} {s : ℝ}

theorem compact_int [IsFiniteMeasure μ] {f : Coord n → ℝ} (hc : Continuous f)
    (hs : ∀ᵐ z ∂μ, Simplex z) : Integrable f μ := by
  obtain ⟨C,hC⟩ := compact_simplex.exists_bound_of_continuousOn hc.continuousOn
  exact (integrable_const C).mono' hc.measurable.aestronglyMeasurable
    (hs.mono fun _ hz => hC _ hz)

theorem block_right (u x : Coord n) (hn : 0 < n) (i : ℕ) :
    Continuous (fun z => block u x z i) :=
  block_cont hn continuous_const continuous_const continuous_id i

theorem block_left (u y : Coord n) (hn : 0 < n) (i : ℕ) :
    Continuous (fun z => block u z y i) :=
  block_cont hn continuous_const continuous_id continuous_const i

theorem action (h : JacobiLaw u x Q) (hn : 0 < n) (hy : Simplex y) (ht : 0 ≤ t) (i : ℕ) :
    ∫ z, block u z y i ∂(Q t : Measure _) = term u x y i t := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    let a := total (params u)
    have H := finite_eq h hn hy i ht
    rw [approx_eq y i h ht,smoothLaw,finite,Finset.sum_range_succ] at H
    have hr (z : Coord n) : kernel u i y z =
        ∑ j ∈ Finset.range (i+1), factor a i j * block u z y j := by
      rw [kernel_symm];exact (recover u z y hn i).symm
    simp_rw [hr] at H
    rw [integral_finsetSum _ (fun j _ => (compact_int (block_left u y hn j)
      (h.support t ht)).const_mul _), Finset.sum_range_succ] at H
    simp_rw [integral_const_mul] at H
    have he : ∑ j ∈ Finset.range i, factor a i j * (∫ z, block u z y j ∂(Q t : Measure _)) =
        ∑ j ∈ Finset.range i, factor a i j * term u x y j t :=
      Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.mp hj)]
    rw [he] at H
    exact mul_left_cancel₀ (factor_pos (one_le_total u hn) le_rfl).ne' (add_left_cancel H.symm)

theorem integrate (ref : Reference μ) (h : JacobiLaw u x Q) (hn : 0 < n)
    (hx : Simplex x) (ht : 0 < t) (f : Coord n → ℝ) :
    ∫ z, f z ∂(Q t : Measure _) = ∫ z, transition u x z t * f z ∂law u μ := by
  rw [q_density ref h hn hx ht,
    integral_withDensity_eq_integral_toReal_smul (q_meas h hn hx ht).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ref.law_inside u] with z hz
  rw [ENNReal.toReal_ofReal (q_pos h hn hx ht hz.simplex).le,smul_eq_mul,
    expansion h hn hx hz.simplex ht]

theorem summable_integrals [IsProbabilityMeasure μ] (hs : ∀ᵐ z ∂μ, Simplex z)
    (hn : 0 < n) (hx : Simplex x) (u : Coord n) (ht : 0 < t)
    {f : Coord n → ℝ} (hf : Continuous f) :
    Summable (fun i => ∫ z, ‖term u x z i t * f z‖ ∂μ) := by
  obtain ⟨C,hC⟩ := compact_simplex.exists_bound_of_continuousOn hf.continuousOn
  have hb := lt_min ht zero_lt_one
  apply Summable.of_norm_bounded ((summable_bound (params_total u) hb).mul_right C)
  intro i
  have he : ∀ᵐ z ∂μ, ‖‖term u x z i t * f z‖‖ ≤ bound (total (params u)) (min t 1) i * C := by
    filter_upwards [hs] with z hz
    rw [norm_norm,norm_mul]
    exact mul_le_mul (term_bound (u := u) hn hx hz le_rfl hb (min_le_right _ _) (min_le_left _ _) i)
      (hC z hz) (norm_nonneg _) (majorant_nonneg (params_total _) _)
  simpa using norm_integral_le_of_norm_le_const he

theorem integrate_series [IsProbabilityMeasure μ] (hs : ∀ᵐ z ∂μ, Simplex z)
    (hn : 0 < n) (hx : Simplex x) (u : Coord n) (ht : 0 < t)
    {f : Coord n → ℝ} (hf : Continuous f) :
    ∫ z, transition u x z t * f z ∂μ =
      ∑' i, (∫ z, block u x z i * f z ∂μ) * Real.exp (-loss u i * t) := by
  have H := integral_tsum_of_summable_integral_norm
    (F := fun i z => term u x z i t * f z)
    (fun i => compact_int (((block_right u x hn i).mul continuous_const).mul hf) hs)
    (summable_integrals hs hn hx u ht hf)
  simp_rw [transition,← tsum_mul_right]
  rw [← H]
  apply tsum_congr
  intro i
  rw [← integral_mul_const]
  exact integral_congr_ae (.of_forall fun z => by unfold term;ring)

theorem propagate (h : JacobiLaw u x Q) (hn : 0 < n) (hy : Simplex y)
    (ht : 0 ≤ t) (hs : 0 < s) :
    ∫ z, transition u z y s ∂(Q t : Measure _) = transition u x y (t+s) := by
  simp_rw [transition_symm u _ y s]
  have H := integrate_series (h.support t ht) hn hy u hs (continuous_const (y := (1:ℝ)))
  simp only [mul_one] at H
  rw [H,transition]
  apply tsum_congr
  intro i
  simp_rw [block_symm u y _ i,action h hn hy ht i,term,mul_assoc,← Real.exp_add]
  ring_nf

theorem semigroup (ref : Reference μ) (h : JacobiLaw u x Q) (hn : 0 < n)
    (hx : Simplex x) (hy : Simplex y) (ht : 0 < t) (hs : 0 < s) :
    ∫ z, transition u x z t * transition u z y s ∂law u μ = transition u x y (t+s) := by
  rw [← integrate ref h hn hx ht (fun z => transition u z y s)]
  exact propagate h hn hy ht.le hs

end FlagAreas.Spectral
