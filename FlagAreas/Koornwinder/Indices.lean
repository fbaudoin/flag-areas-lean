module

public import FlagAreas.Koornwinder.Orthogonal

/-! Multi-indices of bounded degree, grouped by the tail. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.Koornwinder

open FlagAreas.Jacobi

variable {n d m k : ℕ}

def join (m : ℕ) (τ : Index n) : Index (n+1) := Fin.cons m τ

@[simp] theorem join_zero (m : ℕ) (τ : Index n) : join m τ 0 = m := rfl

@[simp] theorem rest_join (m : ℕ) (τ : Index n) : rest (join m τ) = τ := by
  funext i
  simp [rest,join]

@[simp] theorem join_rest (τ : Index (n+1)) : join (τ 0) (rest τ) = τ :=
  coord_ext _ _ (rest_join _ _) rfl

@[simp] theorem degree_join (m : ℕ) (τ : Index n) : degree (join m τ) = m + degree τ := by
  rw [degree_cons,join_zero,rest_join]

def indices : (n d : ℕ) → Finset (Index n)
  | 0, _ => {0}
  | n+1, d => (indices n d).biUnion fun τ =>
      (Finset.range (d-degree τ+1)).image (fun m => join m τ)

theorem mem_indices (τ : Index n) (d : ℕ) : τ ∈ indices n d ↔ degree τ ≤ d := by
  induction n with
  | zero => simp [indices,degree,Subsingleton.elim τ 0]
  | succ n ih =>
    rw [indices,Finset.mem_biUnion]
    constructor
    · rintro ⟨σ,hσ,h⟩
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp h
      rw [degree_join]
      rw [ih] at hσ
      rw [Finset.mem_range] at hm
      omega
    · intro h
      rw [degree_cons] at h
      exact ⟨rest τ,(ih _).mpr (by omega),Finset.mem_image.mpr
        ⟨τ 0,Finset.mem_range.mpr (by omega),join_rest τ⟩⟩

theorem sum_indices (d : ℕ) (F : Index (n+1) → ℝ) :
    ∑ τ ∈ indices (n+1) d, F τ = ∑ σ ∈ indices n d,
      ∑ m ∈ Finset.range (d-degree σ+1), F (join m σ) := by
  rw [indices,Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun σ _ => Finset.sum_image ?_
    intro i _ j _ h
    exact congrFun h 0
  · intro τ _ σ _ hne
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨p,_,he⟩ := Finset.mem_image.mp hk'
    apply hne
    simpa using congrArg rest he.symm

def level (n d : ℕ) := (indices n d).filter fun τ => degree τ = d

@[simp] theorem mem_level (τ : Index n) (d : ℕ) : τ ∈ level n d ↔ degree τ = d := by
  simp [level,mem_indices]
  omega

end FlagAreas.Koornwinder
