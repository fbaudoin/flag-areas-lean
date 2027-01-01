module

public import FlagAreas.Berger.Completion
public import FlagAreas.Berger.Wind

/-! Existence from a sphere point and from interior barycentric coordinates. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Berger

variable {n : ℕ}

open Endpoint Construction

theorem solution [NeZero n] (b : ℝ) (V : Frame n) :
    ∃ (P : ProbabilityMeasure (Sample n)) (U : ℝ → Sample n → Frame n),
      Model b (P : Measure (Sample n)) (history (P : Measure (Sample n))) U ∧
        ∀ᵐ ω ∂(P : Measure (Sample n)), U 0 ω = V := by
  obtain ⟨P,U,p,h₀,H⟩ := matrix_solution (flipFrame V) (basis_skew b)
  exact ⟨P,flipPath U,⟨flip_cont p,H⟩,h₀.mono fun _ h => congrArg flipFrame h⟩

/-- All speeds, including b = 1 (round) and b = sqrt 2 (unitary). -/
theorem sphere_winding (hn : 2 ≤ n) (b : ℝ) (r : Fin n) (z : Row n)
    (hz : OnSphere z) (hne : ∀ j, z j ≠ 0) :
    ∃ (P : ProbabilityMeasure (Sample n)) (U : ℝ → Sample n → Frame n),
      let Z := rowPath U r
      let A := wind Z
      Model b (P : Measure (Sample n)) (history (P : Measure (Sample n))) U ∧
      (∀ᵐ ω ∂(P : Measure (Sample n)), Z 0 ω = z ∧
        ContinuousOn (fun s => A s ω) (Ici 0) ∧
        ∀ s, 0 ≤ s → OnSphere (Z s ω) ∧ ∀ j, Z s ω j ≠ 0 ∧
          (‖Z s ω j‖ : ℂ) * cexp (↑(Complex.arg (z j) + A s ω j) * I) = Z s ω j) ∧
      Transform b P (masses z) (massPath Z) A ∧
      Tendsto (fun t => P.map (fun ω => t⁻¹ • A t ω)) atTop (𝓝 (limitLaw n)) := by
  obtain ⟨V,rfl⟩ := completion r hz
  have hv : InChart V r := hne
  have : NeZero n := ⟨by omega⟩
  obtain ⟨P,U,p,hi⟩ := solution b V
  refine ⟨P,U,p,?_,p.transform hn hv hi,p.limit P hn hv hi⟩
  filter_upwards [hi,(p.interior hn hv hi).paths,p.nonexit hn hv hi,p.log_paths hn hv hi]
    with ω h₀ hc hne' hl
  refine ⟨by rw [rowPath,h₀],hc.2.1,fun s hs => ⟨weights_sum (U s ω) r,fun j =>
    ⟨hne' s hs j,?_⟩⟩⟩
  have he := congrFun (hl.2 s hs) j
  simpa only [rowExp,logState,initialAngles,Complex.exp_add,← Complex.ofReal_exp,
    rowPath,Real.exp_log (norm_pos_iff.mpr (hne' s hs j))] using he

/-- The shifted Jacobi moment problem has a solution for every interior start. -/
theorem jacobi_exists (hn : 2 ≤ n) {x : Coord n} (hx : Dirichlet.inside x) (u : Coord n) :
    ∃ Q : ℝ → ProbabilityMeasure (Coord n), JacobiLaw u x Q := by
  let z : Row n := fun i => ↑(Real.sqrt (x i))
  have he : masses z = x := by
    funext j
    rw [masses]
    simp only [z,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hx.1 j).le]
  have hz : OnSphere z := by
    change ∑ j, masses z j = 1
    rw [he,hx.2]
  have hne (j : Fin n) : z j ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hx.1 j)).ne'
  obtain ⟨P,U,_,_,h,_⟩ := sphere_winding hn 1 ⟨0,by omega⟩ z hz hne
  obtain ⟨Q,hQ,_⟩ := h.2 u
  rw [he] at hQ
  exact ⟨Q,hQ⟩

end FlagAreas.Berger
