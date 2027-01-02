module

public import FlagAreas.SimplexJacobi.EvolutionL2
public import FlagAreas.SimplexJacobi.Weak

/-! The Jacobi kernel realizes the diagonal semigroup on all real L² functions. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.SimplexJacobi

open FlagAreas.Jacobi
open FlagAreas.Koornwinder (rest degree_cons poly_rest)
variable {n d m k : ℕ}

open FlagAreas.Koornwinder (power_split indices mem_indices level mem_level)
variable {u : Shape (n+1)} {x y : Coord (n+1)}


open scoped RealInnerProductSpace InnerProductSpace
open Submodule
variable {τ σ : Index n}

variable {f g : Space u}


variable {t : ℝ}

theorem kernel_mem (u : Shape (n+1)) (hx : Simplex x) (ht : 0 < t) :
    MemLp (fun z => transition u x z t) 2 (distLaw u) := by
  refine MemLp.of_bound (integrable u hx ht).aestronglyMeasurable (∑' i, bound u t i) ?_
  filter_upwards [support u] with z hz
  exact (norm_tsum_le_tsum_norm (term_summable u hx hz ht).norm).trans
    ((term_summable u hx hz ht).norm.tsum_le_tsum (term_bound u hx hz ht le_rfl)
      (summable_bound u ht))

theorem pointwise (f : Space u) (hx : Simplex x) (ht : 0 < t) :
    HasSum (fun τ => coord (evolution u t f) τ * normalized u τ x)
      (pair u (fun z => transition u x z t) f) := by
  let v := (kernel_mem u hx ht).toLp _
  have hv : (v : Coord (n+1) → ℝ) =ᵐ[distLaw u] fun z => transition u x z t :=
    (kernel_mem u hx ht).coeFn_toLp
  have H (τ : Index n) : coord v τ = normalized u τ x * Real.exp (-loss u (degree τ) * t) := by
    rw [coord_eq,← eigenfunction u hx ht τ]
    apply integral_congr_ae
    filter_upwards [hv] with z hz
    rw [hz]
  have E : pair u (fun z => transition u x z t) f = ⟪v,f⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv] with z hz
    rw [Real.inner_apply,hz]
  rw [E]
  apply (parseval v f).congr_fun
  intro τ
  rw [H,evolution_coord,damping,max_eq_left ht.le]
  ring

theorem finite_ae (f : Space u) (s : Finset (Index n)) :
    ∀ᵐ z ∂distLaw u, (∑ τ ∈ s, coord f τ • vector u τ : Space u) z =
      ∑ τ ∈ s, coord f τ * normalized u τ z := by
  filter_upwards [Lp.coeFn_finsetSum s (fun τ => coord f τ • vector u τ),
    ae_all_iff.mpr (fun τ => Lp.coeFn_smul (coord f τ) (vector u τ)),
    ae_all_iff.mpr (vector_ae u)] with z hz hs hv
  rw [hz,Finset.sum_apply]
  exact Finset.sum_congr rfl fun τ _ => by rw [hs τ,Pi.smul_apply,hv τ,smul_eq_mul]

theorem kernel_action (f : Space u) (ht : 0 < t) :
    (evolution u t f : Coord (n+1) → ℝ) =ᵐ[distLaw u]
      fun z => pair u (fun y => transition u z y t) f := by
  let g := evolution u t f
  have H : Tendsto (fun s : Finset (Index n) => ∑ τ ∈ s, coord g τ • vector u τ)
      atTop (𝓝 g) := by
    change HasSum (fun τ => coord g τ • vector u τ) g
    simpa only [coord,basis_apply] using (basis u).hasSum_repr g
  obtain ⟨S,hS,h⟩ := (tendstoInMeasure_of_tendsto_Lp H).exists_seq_tendsto_ae'
  filter_upwards [support u,h,ae_all_iff.mpr (fun i => finite_ae g (S i))] with z hz he hk
  apply tendsto_nhds_unique he
  exact ((pointwise f hz ht).comp hS).congr' (.of_forall fun i => (hk i).symm)

end FlagAreas.SimplexJacobi
