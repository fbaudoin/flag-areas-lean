module

public import FlagAreas.SimplexJacobi.Integration

/-! The simplex with the last barycentric coordinate omitted. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory
open FlagAreas.Endpoint FlagAreas.Dirichlet FlagAreas.Spectral FlagAreas.SimplexJacobi

@[expose] public noncomputable section

namespace FlagAreas.Reduced

open FlagAreas.Koornwinder (rest)
variable {n : ℕ} {u : Shape (n+1)} {x : Coord n}


def drop (y : Coord (n+1)) : Coord n := fun i => y i.castSucc
def lift (x : Coord n) : Coord (n+1) := Fin.snoc x (1 - ∑ i, x i)

@[simp] theorem lift_get (x : Coord n) (i : Fin n) : lift x i.castSucc = x i := by
  simp [lift]

@[simp] theorem lift_last (x : Coord n) : lift x (Fin.last n) = 1 - ∑ i, x i := by simp [lift]

@[simp] theorem drop_lift (x : Coord n) : drop (lift x) = x := funext (lift_get x)

theorem lift_sum (x : Coord n) : ∑ i, lift x i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp

theorem lift_drop {y : Coord (n+1)} (hy : ∑ i, y i = 1) : lift (drop y) = y := by
  funext i
  cases i using Fin.lastCases with
  | cast j => rw [lift_get];rfl
  | last =>
    rw [lift_last]
    unfold drop
    rw [Fin.sum_univ_castSucc] at hy
    linarith

@[fun_prop] theorem lift_cont : Continuous (lift (n := n)) := by
  apply continuous_pi
  intro i
  cases i using Fin.lastCases <;> simp only [lift_get,lift_last] <;> fun_prop

@[fun_prop] theorem drop_cont : Continuous (drop (n := n)) := by unfold drop;fun_prop

def region (n : ℕ) := {x : Coord n | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}

theorem mem_region (x : Coord n) : x ∈ region n ↔ inside (lift x) := by
  constructor
  · intro h
    refine ⟨?_,lift_sum x⟩
    intro i
    cases i using Fin.lastCases with
    | cast j => simpa using h.1 j
    | last => rw [lift_last];exact sub_pos.mpr h.2
  · intro h
    exact ⟨fun i => by simpa using h.1 i.castSucc,
      sub_pos.mp (by simpa using h.1 (Fin.last n))⟩

theorem region_meas (n : ℕ) : MeasurableSet (region n) := by
  rw [show region n = lift ⁻¹' {z | inside z} from Set.ext (fun x => mem_region x)]
  exact lift_cont.measurable inside_meas

def join (z : ℝ) (x : Coord n) : Coord (n+1) := Fin.cons z x

@[fun_prop] theorem join_cont :
    Continuous (fun p : ℝ × Coord n => join p.1 p.2) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases <;> simp only [join,Fin.cons_zero,Fin.cons_succ] <;> fun_prop

theorem lift_join (z : ℝ) (x : Coord n) :
    lift (join z ((1-z) • x)) = splitPoint (z,lift x) := by
  have he : ∑ i, splitPoint (z,lift x) i = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [splitPoint,Fin.cons_zero,Fin.cons_succ,← Finset.mul_sum,lift_sum]
    ring
  refine Eq.trans (congrArg lift ?_) (lift_drop he)
  funext i
  cases i using Fin.cases <;> simp [drop,join,splitPoint]

end FlagAreas.Reduced
