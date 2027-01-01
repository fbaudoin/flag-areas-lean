module

public import FlagAreas.Joint.Generator
public import FlagAreas.Patching.Version

/-! A smooth matrix extension over a logarithm branch of the pivot row. -/

open Filter Topology MeasureTheory Set Matrix Complex FlagAreas.Geometry
open scoped NNReal Matrix.Norms.Operator ComplexConjugate

@[expose] public noncomputable section

namespace FlagAreas.Joint

variable {n : ℕ}


variable (r : Fin n) (a : Coord n) {F : Space n → ℂ} {G : Mat n → ℂ}

def Agrees (r : Fin n) (a : Coord n) (F : Space n → ℂ) (G : Mat n → ℂ) (K : Row n) :=
  ∀ M : Mat n, rowExp K = M r → G M = F (ratios r M,angles a K)

theorem extension (L : Row n) (hf : ContDiff ℝ 2 F) :
    ∃ G : Mat n → ℂ, ContDiff ℝ 2 G ∧ ∀ᶠ K in 𝓝 L, Agrees r a F G K := by
  have he : ∀ᶠ y in 𝓝 (rowExp L), (∀ j, y j ≠ 0) ∧ ContDiffAt ℝ 2 (branch a L) y := by
    refine Eventually.and (eventually_all.mpr fun j => ?_)
      ((branch_smooth a L).eventually (by norm_num))
    exact (continuous_apply j).continuousAt.eventually_ne (exp_ne_zero _)
  obtain ⟨d,hd,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  let b : ContDiffBump (rowExp L) := ⟨d/2,d,half_pos hd,half_lt_self hd⟩
  let G (M : Mat n) := (b (M r) : ℂ) * F (ratios r M,branch a L (M r))
  refine ⟨G,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro M
    by_cases h : M r ∈ tsupport b
    · rw [b.tsupport_eq] at h
      obtain ⟨hn,hc⟩ := hball h
      have hr := (row_smooth r).contDiffAt (x := M)
      have hs := ratios_smooth r ((pivotProduct_ne r M).mpr hn)
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp M (b.contDiffAt.comp M hr)).mul
        (hf.contDiffAt.comp (f := fun X : Mat n => (ratios r X,branch a L (X r))) M
          (hs.prodMk (hc.comp (g := branch a L) M hr)))
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [((row_smooth r).continuous.tendsto M).eventually
        (notMem_tsupport_iff_eventuallyEq.mp h)] with X hx
      simp [G,hx]
  · filter_upwards [rowExp_continuous.continuousAt.eventually b.eventuallyEq_one,
      branch_local a L] with K hk hb
    intro M hM
    simp [G,← hM,hk,hb]

theorem local_generator {L : Row n} (hf : ContDiff ℝ 2 F)
    (hG : ∀ᶠ K in 𝓝 L, Agrees r a F G K) (U : Frame n) (hL : rowExp L = U r) :
    matrixOperator horizontalDir G U = generator r F (ratios r U) (angles a L) := by
  have hu : InChart U r := fun j => by rw [← hL]; exact exp_ne_zero _
  rw [← generator_eq U r hu hf.contDiffAt]
  unfold matrixOperator
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let H := horizontalDir i j
  have he : (fun t => G (flow U H t)) =ᶠ[𝓝 0] fun t =>
      (F ∘ localRead U r (angles a L)) (flow U H t) := by
    filter_upwards [(logCurve_tendsto L U r H hu).eventually hG,
      logCurve_exp U r H hL] with t ht he
    have e := ht _ he
    rw [logCurve_angles] at e
    exact e
  exact he.deriv.deriv_eq

end FlagAreas.Joint
