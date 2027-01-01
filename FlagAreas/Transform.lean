module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The deterministic part of the proof of the area limit in Section 4.4. -/

open Filter Topology
noncomputable section

@[expose] public section

namespace FlagAreas

variable {n : ℕ}

/-- The real value of the proposed limiting characteristic function. -/
def limitValue (u : Fin n → ℝ) : ℝ :=
  Real.exp (-((n : ℝ) - 1) * ∑ j, |u j|)

/-- The sum runs over ordered pairs, as in the manuscript. -/
def crossTerm (u : Fin n → ℝ) : ℝ :=
  ∑ j, ∑ k ∈ Finset.univ.erase j, (u j * u k + |u j * u k|)

/-- The factor on the terminal radial coordinates in the integrated identity. -/
def terminalWeight (u : Fin n → ℝ) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ j, x j ^ (|u j| / 2 / t)

/-- Right side of the weighted expectation identity, with initial radii squared x. -/
def weightedRhs (x u : Fin n → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-((n : ℝ) - 1) * (∑ j, |u j|) - crossTerm u / 2 / t) *
    terminalWeight u t x

private theorem div_time (a : ℝ) :
    Tendsto (fun t : ℝ => a / t) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

theorem terminalWeight_tendsto {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) (u : Fin n → ℝ) :
    Tendsto (fun t => terminalWeight u t x) atTop (𝓝 1) := by
  have h (j : Fin n) : Tendsto (fun t : ℝ => x j ^ (|u j| / 2 / t)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuous_const_rpow (hx j).ne').continuousAt.tendsto.comp
        (div_time (|u j| / 2))
  simpa [terminalWeight] using tendsto_finsetProd Finset.univ (fun j _ => h j)

theorem weightedRhs_tendsto {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) (u : Fin n → ℝ) :
    Tendsto (weightedRhs x u) atTop (𝓝 (limitValue u)) := by
  have he := ((div_time (crossTerm u / 2)).const_sub
    (-((n : ℝ) - 1) * ∑ j, |u j|)).rexp
  simpa only [sub_zero, mul_one] using! he.mul (terminalWeight_tendsto hx u)

/-- An error bound allows removal of the terminal weight. The probabilistic
identity and boundary estimate must be supplied by the caller. -/
theorem transform_tendsto {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) (u : Fin n → ℝ)
    {φ : ℝ → ℂ} {err : ℝ → ℝ}
    (bound : ∀ᶠ t in atTop, dist (weightedRhs x u t : ℂ) (φ t) ≤ err t)
    (small : Tendsto err atTop (𝓝 0)) :
    Tendsto φ atTop (𝓝 (limitValue u : ℂ)) := by
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (weightedRhs_tendsto hx u)).congr_dist
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
    (Eventually.of_forall fun _ => dist_nonneg) bound

/-- The factor in the winding transform at frequency u/t is exp(c/t). -/
theorem winding_tendsto (μ : ℝ) (u : Fin n → ℝ) {φ ψ : ℝ → ℂ}
    (hφ : Tendsto φ atTop (𝓝 (limitValue u : ℂ)))
    (link : ∀ᶠ t in atTop, ψ t =
      (Real.exp ((-(∑ j, u j ^ 2) + (2 - μ ^ 2) / 2 * (∑ j, u j) ^ 2) / t) : ℂ) * φ t) :
    Tendsto ψ atTop (𝓝 (limitValue u : ℂ)) := by
  have h (c : ℝ) : Tendsto (fun t : ℝ => (Real.exp (c / t) : ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero, Complex.ofReal_one] using Complex.continuous_ofReal.continuousAt.tendsto.comp (div_time c).rexp
  simpa only [one_mul] using ((h (-(∑ j, u j ^ 2) + (2 - μ ^ 2) / 2 * (∑ j, u j) ^ 2)).mul hφ).congr'
    (link.mono fun _ eq => eq.symm)

end FlagAreas
