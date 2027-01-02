module

public import FlagAreas.Yor.Uniform

/-! The periodized spherical density and all angular lattice probabilities. -/

open MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus normalized
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped ENNReal

@[expose] public noncomputable section

namespace FlagAreas.Yor

open Period Loop Bridge
open Surface (normalized polar)
variable {n : ℕ} {μ : Measure (Coord n)} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Coord n} {Y : Ω → State n} {U : Coord n → ℝ≥0∞}
    {V : Coord n → State n → ℝ≥0∞}

theorem representative (w : Row n) :
    ∃ a : State n, (∀ j, a j ∈ Ico 0 (2*π)) ∧ absolute (masses w) a = w := by
  let f (z : ℂ) := if 0 ≤ z.arg then z.arg else z.arg + 2*π
  refine ⟨WithLp.toLp 2 (fun j => f (w j)),?_,?_⟩
  · intro j
    change f (w j) ∈ Ico 0 (2*π)
    unfold f
    split
    · exact ⟨by assumption,by linarith [Complex.arg_le_pi (w j),pi_pos]⟩
    · exact ⟨by linarith [Complex.neg_pi_lt_arg (w j),pi_pos],by linarith⟩
  funext j
  change (↑(√(‖w j‖ ^ 2)) : ℂ) * Complex.exp (↑(f (w j)) * Complex.I) = w j
  rw [Real.sqrt_sq (norm_nonneg _)]
  unfold f
  split
  · exact Complex.norm_mul_exp_arg_mul_I _
  rw [Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.exp_two_pi_mul_I,mul_one,Complex.norm_mul_exp_arg_mul_I]

def periodized (U : Coord n → ℝ≥0∞) (V : Coord n → State n → ℝ≥0∞) :=
  total (fun _ => 1) (joint U V)

theorem periodized_eq (U : Coord n → ℝ≥0∞) (V : Coord n → State n → ℝ≥0∞)
    {x : Coord n} (hi : inside x) (a : State n) :
    periodized U V (absolute x a) =
      ENNReal.ofReal ((2*π)^n) * (U x * ∑' k : Fin n → ℤ, V x (a + radians (grid k))) := by
  have hz : ∀ _ : Fin n, (1 : ℂ) ≠ 0 := fun _ => one_ne_zero
  have h : polar (fun _ => 1) (absolute x a) = (x,wrap (revolutions a)) := by
    rw [absolute_eq]
    exact Surface.polar_vector hz (x,wrap (revolutions a)) hi
  have m : masses (absolute x a) = x := congrArg Prod.fst h
  unfold periodized total
  rw [← (Equiv.addLeft (index (revolutions a))).tsum_eq,← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  have e : grid (index (revolutions a) + k) = grid (index (revolutions a)) + grid k := by
    ext i
    simp [Period.grid]
  simp only [Equiv.coe_addLeft,joint,branch,h,m,e,← add_assoc,repr_index,factor]
  rw [show ∀ x y : Coord n, radians (x+y) = radians x + radians y from
    fun x y => by simp [radians,smul_add],radians_revolutions]

variable [IsProbabilityMeasure P] [IsFiniteMeasure μ]

theorem density (ref : Reference μ) (hn : 0 < n)
    (hx : Measurable X) (hy : Measurable Y)
    (hu : Measurable U) (hv : Measurable (Function.uncurry V))
    (hr : P.map X = (law 0 μ).withDensity U)
    (hc : ∀ᵐ x ∂P.map X, condDistrib Y X P x = volume.withDensity (V x)) :
    P.map (fun ω => absolute (X ω) (Y ω)) = (normalized n).withDensity (periodized U V) := by
  rw [absolute_eq]
  have hz : ∀ _ : Fin n, (1 : ℂ) ≠ 0 := fun _ => one_ne_zero
  exact image ref hn hz (joint_meas hu hv)
    (hx.prodMk ((revolutions_cont n).measurable.comp hy)) (convert_law ref hn hx hy hu hv hr hc)

/-- Uniform probability in n free coordinates, absolute angles in radians.
One exceptional set works for all representatives and all lattice indices.
For positive density, the displayed atoms exhaust the probability. -/
theorem lattice {X : Ω → Coord (n+1)} {Y : Ω → State (n+1)}
    {U : Coord (n+1) → ℝ≥0∞} {V : Coord (n+1) → State (n+1) → ℝ≥0∞}
    (hx : Measurable X) (hy : Measurable Y)
    (hu : Measurable U) (hv : Measurable (Function.uncurry V))
    (hr : P.map X = (uniform n).withDensity U)
    (hc : ∀ᵐ x ∂P.map X, condDistrib Y X P x = volume.withDensity (V x))
    {p : Row (n+1) → ℝ≥0∞} (hp : Measurable p)
    (hd : P.map (fun ω => absolute (X ω) (Y ω)) = (normalized (n+1)).withDensity p) :
    ∀ᵐ w ∂normalized (n+1),
      let x := masses w
      let K := condDistrib Y (fun ω => absolute (X ω) (Y ω)) P w
      inside x ∧ (∃ a : State (n+1), (∀ j, a j ∈ Ico 0 (2*π)) ∧ absolute x a = w) ∧
      ∀ a : State (n+1), absolute x a = w →
        let θ := fun k : Fin (n+1) → ℤ => a + (2*π : ℝ) • WithLp.toLp 2 (fun i => (k i : ℝ))
        p w = ENNReal.ofReal ((2*π)^(n+1)) * (U x * ∑' k, V x (θ k)) ∧
        (0 < p w →
          (∀ k, K {θ k} = ENNReal.ofReal ((2*π)^(n+1)) * (U x * V x (θ k)) / p w) ∧
          ∑' k, K {θ k} = 1) := by
  have hn := Nat.succ_pos n
  obtain ⟨ν,hν,ref⟩ := reference_exists hn
  rw [uniform_eq ref] at hr
  have H := conditional_atoms ref hn hx hy hu hv hr hc hp hd
  have hfin : ∫⁻ w, p w ∂normalized (n+1) ≠ ∞ := by
    rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,← hd]
    exact measure_ne_top _ _
  have E : p =ᵐ[normalized (n+1)] periodized U V :=
    (withDensity_eq_iff hp.aemeasurable (total_meas _ (joint_meas hu hv)).aemeasurable hfin).mp
      (hd.symm.trans (density ref hn hx hy hu hv hr hc))
  filter_upwards [inside_masses n,H,E,ae_lt_top hp hfin] with w h hw he ht
  refine ⟨h,representative w,?_⟩
  intro a ha
  have e := periodized_eq U V h a
  rw [ha] at e
  have d := he.trans e
  refine ⟨d,fun hpos => ⟨hw hpos _ a h ha,?_⟩⟩
  dsimp only
  simp_rw [hw hpos _ a h ha,div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left]
  exact (congrArg (· * (p w)⁻¹) d.symm).trans (ENNReal.mul_inv_cancel hpos.ne' ht.ne)

end FlagAreas.Yor
