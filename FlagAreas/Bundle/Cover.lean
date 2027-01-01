module

public import FlagAreas.Geometry.Torus
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! The cylindrical parametrization in §4.1 is a covering with period lattice (2πℤ)ⁿ. -/

open Filter Topology Set Matrix FlagAreas.Geometry
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Bundle

variable {n : ℕ} {r : Fin n}

abbrev Period := AddSubgroup.zmultiples (2 * Real.pi)
abbrev Lattice (n : ℕ) := Fin n → Period
abbrev Cylinder (r : Fin n) := Geometry.Affine r × (Fin n → ℝ)

def wrap (r : Fin n) : Cylinder r → Geometry.Affine r × Torus n :=
  Prod.map id (Pi.map fun _ => Circle.exp)

def cover (r : Fin n) := (chartHomeomorph r).symm ∘ wrap r

local instance translate (r : Fin n) : AddAction (Lattice n) (Cylinder r) where
  vadd g p := (p.1,fun j => g j +ᵥ p.2 j)
  zero_vadd p := Prod.ext rfl (funext fun j => zero_vadd Period (p.2 j))
  add_vadd g h p := Prod.ext rfl (funext fun j => add_vadd (g j) (h j) (p.2 j))

theorem wrap_quotient (r : Fin n) : IsAddQuotientCoveringMap (wrap r) (Lattice n) where
  toIsQuotientMap := by
    have H : IsOpenQuotientMap (id : Geometry.Affine r → Geometry.Affine r) :=
      ⟨Function.surjective_id,continuous_id,fun S hs => by simpa using hs⟩
    exact (H.prodMap (.piMap fun _ =>
      Circle.isAddQuotientCoveringMap_exp.isOpenQuotientMap)).isQuotientMap
  continuous_const_vadd g := by
    apply Continuous.prodMk continuous_fst
    exact continuous_pi fun j => (Circle.isAddQuotientCoveringMap_exp.continuous_const_vadd
      (g j)).comp ((continuous_apply j).comp continuous_snd)
  apply_eq_iff_mem_orbit := by
    intro p q
    change (p.1,fun j => Circle.exp (p.2 j)) = (q.1,fun j => Circle.exp (q.2 j)) ↔
      ∃ g : Lattice n, (q.1,fun j => g j +ᵥ q.2 j) = p
    constructor
    · intro h
      obtain ⟨e,f⟩ := Prod.mk.inj h
      have K (j : Fin n) := Circle.isAddQuotientCoveringMap_exp.apply_eq_iff_mem_orbit.mp
        (congrFun f j)
      choose g hg using K
      exact ⟨g,Prod.ext e.symm (funext hg)⟩
    rintro ⟨g,rfl⟩
    exact Prod.ext rfl (funext fun j =>
      Circle.isAddQuotientCoveringMap_exp.apply_eq_iff_mem_orbit.mpr ⟨g j,rfl⟩)
  disjoint p := by
    choose U hU h using fun j => Circle.isAddQuotientCoveringMap_exp.disjoint (p.2 j)
    refine ⟨⋂ j, (fun x : Cylinder r => x.2 j) ⁻¹' U j,Filter.iInter_mem.mpr ?_,?_⟩
    · exact fun j => ((continuous_apply j).comp continuous_snd).continuousAt (hU j)
    rintro g ⟨_,⟨x,hx,rfl⟩,hy⟩
    funext j
    exact h j (g j) ⟨_,⟨x.2 j,mem_iInter.mp hx j,rfl⟩,mem_iInter.mp hy j⟩

theorem covering (r : Fin n) : IsCoveringMap (cover r) :=
  (wrap_quotient r).isCoveringMap.homeomorph_comp (chartHomeomorph r).symm

theorem cover_surjective (r : Fin n) : Function.Surjective (cover r) :=
  (chartHomeomorph r).symm.surjective.comp (wrap_quotient r).isOpenQuotientMap.surjective

theorem cover_eq (p q : Cylinder r) : cover r p = cover r q ↔
    p.1 = q.1 ∧ ∃ k : Fin n → ℤ, ∀ j, p.2 j = q.2 j + k j * (2 * Real.pi) := by
  rw [cover,Function.comp_apply,Function.comp_apply,(chartHomeomorph r).symm.injective.eq_iff,
    (wrap_quotient r).apply_eq_iff_mem_orbit]
  constructor
  · rintro ⟨g,rfl⟩
    choose k hk using fun j => AddSubgroup.mem_zmultiples_iff.mp (g j).property
    refine ⟨rfl,k,fun j => ?_⟩
    change (g j : ℝ) + q.2 j = _
    rw [← hk j,zsmul_eq_mul,add_comm]
  rintro ⟨he,k,hk⟩
  let g : Lattice n := fun j => ⟨k j • (2 * Real.pi),AddSubgroup.mem_zmultiples_iff.mpr ⟨k j,rfl⟩⟩
  refine ⟨g,Prod.ext he.symm (funext fun j => ?_)⟩
  change k j • (2 * Real.pi) + q.2 j = p.2 j
  rw [hk j,zsmul_eq_mul,add_comm]

end FlagAreas.Bundle
