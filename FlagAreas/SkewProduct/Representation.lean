module

public import FlagAreas.SkewProduct.Row

/-! Section 5. The two process identities for the squared moduli and continuous angles. -/

open FlagAreas.Berger FlagAreas.Construction
open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.SkewProduct

variable {n : ℕ}


open ProbabilityTheory Area

variable {r : Fin n} {z : Row n} {W : FullFlag n}

theorem match_frame (hne : ∀ j, z j ≠ 0) (hw : W.weights r = masses z) :
    ∃ V : Frame n, flag V = W ∧ V r = z := by
  obtain ⟨U,rfl⟩ := flag_surjective W
  rw [flag_weights] at hw
  have E (j : Fin n) : ‖U r j‖ = ‖z j‖ := by
    have H : ‖U r j‖^2 = ‖z j‖^2 := congrFun hw j
    nlinarith [norm_nonneg (U r j),norm_nonneg (z j)]
  have hn (j : Fin n) : U r j ≠ 0 := norm_ne_zero_iff.mp ((E j).symm ▸ norm_ne_zero_iff.mpr (hne j))
  let a : Torus n := fun j => ⟨z j / U r j,mem_sphere_zero_iff_norm.mpr
    (by rw [norm_div,E,div_self (norm_ne_zero_iff.mpr (hne j))])⟩
  refine ⟨U * phaseMatrix a,Symmetry.flag_phase U a,?_⟩
  funext j
  rw [rotate_entry]
  exact mul_div_cancel₀ _ (hn j)

abbrev Law (n : ℕ) := ProbabilityMeasure (Sample n)
abbrev Hist (n : ℕ) := Filtration ℝ≥0 (inferInstance : MeasurableSpace (Sample n))
abbrev FlagPath (n : ℕ) := ℝ → Sample n → FullFlag n
abbrev Angles (n : ℕ) := ℝ → Sample n → State n
abbrev SpherePath (n : ℕ) := ℝ → Sample n → Row n

structure WithArea (P : Law n) (ℱ : Hist n) (r : Fin n) (W : FullFlag n)
    (X : FlagPath n) (A : Angles n) : Prop where
  diffusion : FlagDiffusion P ℱ r X
  initial : ∀ᵐ x ∂(P : Measure _), X 0 x = W
  adapted : ∀ t : ℝ≥0, Measurable[ℱ t] (A t)
  cont : ∀ᵐ x ∂(P : Measure _), ContinuousOn (fun s => A s x) (Ici 0)
  sums : AllSums P r (flagCoordinates X r) A

structure FromPoint (P : Law n) (ℱ : Hist n) (b : ℝ) (z : Row n) (Z : SpherePath n) : Prop where
  diffusion : Diffusion b P ℱ Z
  initial : ∀ᵐ x ∂(P : Measure _), Z 0 x = z
  interior : ∀ᵐ x ∂(P : Measure _), ∀ s, 0 ≤ s → ∀ j, Z s x j ≠ 0
  cont : ∀ᵐ x ∂(P : Measure _), ContinuousOn (fun s => wind Z s x) (Ici 0)

def areaLaw (P : Law n) (r : Fin n) (X : FlagPath n) (A : Angles n) (B : ℝ≥0 → Noise → ℝ) :=
  ((P : Measure _).prod (copies n wiener)).map (areaTrace r X A B)

def commonLaw (P : Law n) (Z : SpherePath n) (B : ℝ≥0 → Noise → ℝ) :=
  ((P : Measure _).prod wiener).map (commonTrace Z B 1)

/-- The three measures here are laws of entire paths of pairs.
Each product space supplies the indicated independent Brownian input. -/
theorem representation (hn : 2 ≤ n) (hz : OnSphere z)
    (hne : ∀ j, z j ≠ 0) (hw : W.weights r = masses z) :
    ∃ (P Q R : Law n) (ℱ 𝒢 ℋ : Hist n) (X : FlagPath n) (A : Angles n)
      (Y Z : SpherePath n) (B : ℝ≥0 → Noise → ℝ),
      WithArea P ℱ r W X A ∧ FromPoint Q 𝒢 (Real.sqrt 2) z Y ∧ FromPoint R ℋ 1 z Z ∧
      IsBrownianReal B wiener ∧ (∀ t, Measurable (B t)) ∧
      areaLaw P r X A B = (Q : Measure _).map (polarTrace Y) ∧
      (Q : Measure _).map (polarTrace Y) = commonLaw R Z B := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨V,rfl,hv⟩ := match_frame hne hw
  have hv' : InChart V r := by intro j; rw [hv]; exact hne j
  obtain ⟨P,U,p,hu,hp⟩ := matrix_solution V horizontalDir_skew
  obtain ⟨Q,T,q,ht,hq⟩ := matrix_solution V direction_skew
  obtain ⟨R,ℋ,Z,a,ha,_⟩ := sphere_diffusion hn 1 z hz hne
  obtain ⟨B,h,hm,_⟩ := brownian_exists
  have e := hp.nonexit (fun M => horizontal_data M r) hn hv' p.paths hu
  have g := hq.nonexit (fun M => unitary_data M r) hn hv' q.paths ht
  have d := unitary_diffusion q hq r
  have h0 : ∀ᵐ y ∂(Q : Measure _), rowPath T r 0 y = z :=
    ht.mono fun y hy => by rw [rowPath,hy,hv]
  have h1 := ha.mono fun _ hx => hx.1
  have h2 := ha.mono fun _ hx s hs j => (hx.2.2 s hs j).1
  refine ⟨P,Q,R,_,_,ℋ,projection U,wind (rowPath U r),rowPath T r,Z,B,
    ⟨horizontal_projection hn hv' p hu hp,hu.mono fun x hx => congrArg flag hx,
      wind_adapted (fun t j => p.entry t r j),?_,?_⟩,
    ⟨d,h0,g,?_⟩,⟨a,h1,h2,ha.mono fun _ hx => hx.2.1⟩,h,hm,
    flag_rotation hn hv' p hp q hq hu ht h hm,?_⟩
  · exact (p.lift e).paths.mono fun _ hx => hx.2
  · unfold projection
    rw [flagCoordinates_eq]
    exact fun t ht M b j => horizontal_partition_area b hn hv' p hu hp t ht M j
  · exact (q.lift g).paths.mono fun _ hx => hx.2
  · symm
    apply common_law a d h hm _ _ h2
    · rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    · rw [Measure.map_congr (show Z 0 =ᵐ[(R : Measure _)] fun _ => z from h1),
        Measure.map_congr (show rowPath T r 0 =ᵐ[(Q : Measure _)] fun _ => z from h0)]
      simp

end FlagAreas.SkewProduct
