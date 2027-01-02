module

public import FlagAreas.JacobiProcess.Problem
public import FlagAreas.Normal.Problem

/-! Intertwining of the flag generator and the Jacobi polynomial generator on all faces. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral

@[expose] public noncomputable section

namespace FlagAreas.JacobiProcess

open FlagAreas.Koornwinder (rest)
open SimplexJacobi (Shape)
variable {n : ℕ} {u : Shape (n+1)} {x y : Coord (n+1)} {t s : ℝ}


open FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator FlagAreas.Normal
open SimplexJacobi (partialAt generator)
variable {d : ℕ} {f : Coord n → ℝ}

theorem poly_smooth (hf : Poly d f) : ContDiff ℝ 2 f := by
  induction hf with
  | mon k _ => unfold power;fun_prop
  | add _ _ h g => exact h.add g
  | scale c _ h => exact contDiff_const.mul h

theorem poly_partial (hf : Poly d f) (i : Fin n) :
    D i (fun x => (f x:ℂ)) = fun x => (partialAt i f x:ℂ) :=
  funext fun x => (SimplexJacobi.differentiable hf i x).hasDerivAt.ofReal_comp.deriv

theorem poly_joint (hf : Poly d f) (x a : Coord n) :
    jointGenerator (fun y _ => (f y:ℂ)) x a = ↑(2 * generator (shapes 0) f x) := by
  have H (b : ℂ) (i : Fin n) : D i (fun _ => b) = fun _ => 0 := by
    funext w
    simp [D]
  simp only [jointGenerator,H,poly_partial hf,poly_partial (SimplexJacobi.partial_poly _ hf),
    mul_zero,add_zero,generator,SimplexJacobi.sum,shapes,Pi.zero_apply,abs_zero,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    Finset.mul_sum,Complex.ofReal_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub]
  have e : (∑ j ∈ Finset.univ.erase i, ↑(-2 * x i * x j) *
      (partialAt j (partialAt i f) x : ℂ)) =
      -2 * (x i:ℂ) * ∑ j ∈ Finset.univ.erase i, (x j:ℂ) * ↑(partialAt j (partialAt i f) x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast;ring
  push_cast at e ⊢
  rw [e]
  ring

def pull (r : Fin n) (f : Coord n → ℝ) (M : Mat n) : ℂ := f (masses (M r))

theorem pull_smooth (r : Fin n) (hf : Poly d f) : ContDiff ℝ 2 (pull r f) :=
  Complex.ofRealCLM.contDiff.comp ((poly_smooth hf).comp (masses_smooth.comp (row_smooth r)))

theorem pull_op {D : Directions n} {B : Cov n} {r : Fin n}
    (h : ∀ X : Frame n, matrixData D (X r) = rowModel B (X r))
    (hf : Poly d f) (V : Frame n) :
    matrixOperator D (pull r f) V = ↑(2 * generator (shapes 0) f (weights V r)) := by
  let g (y : Coord n) := (f y:ℂ)
  have hc : ContDiffAt ℝ 2 (fun p : Coord n × Coord n => g p.1) (weights V r,0) :=
    (Complex.ofRealCLM.contDiff.comp ((poly_smooth hf).comp contDiff_fst)).contDiffAt
  change squares D V r 0 (fun y _ => g y) = _
  rw [squares_radial D V r 0 g hc,h]
  exact (polar_radial B (V r) g 0).trans (poly_joint hf _ _)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {W : ℝ → Ω → FullFlag n}

def massPoint (r : Fin (n+1)) (V : FullFlag (n+1)) : Point n :=
  ⟨V.weights r,by
    obtain ⟨U,rfl⟩ := flag_surjective V
    rw [flag_weights]
    exact ⟨weights_mem U r,weights_sum U r⟩⟩

theorem mass_cont (r : Fin (n+1)) : Continuous (massPoint r) :=
  Continuous.subtype_mk (continuous_pi fun i => Normal.weight_cont r i) _

theorem flag_test (p : Normal.Diffusion P ℱ W) (r : Fin n) (hf : Poly d f) :
    LocalTest P ℱ (fun t ω => (f ((W t ω).weights r) : ℂ))
      (fun t ω => (↑(2 * generator (shapes 0) f ((W t ω).weights r)):ℂ)) := by
  let g (V : FullFlag n) := (f (V.weights r):ℂ)
  have he (V : Frame n) : pull r f V = g (flag V) := by
    unfold g
    rw [flag_weights]
    rfl
  have h : Normal.Smooth g := ⟨_,pull_smooth r hf,he⟩
  have E (V : FullFlag n) : h.laplacian V / 2 =
      ↑(2 * generator (shapes 0) f (V.weights r)) := by
    obtain ⟨U,rfl⟩ := flag_surjective V
    rw [h.lap_of_extension he,flag_weights,pull_op (fun V => unitary_data V r) hf U]
    ring
  have H := p.problem g h
  simp_rw [E] at H
  exact H
end FlagAreas.JacobiProcess
