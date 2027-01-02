module

public import FlagAreas.Transport.Section

/-! Cancellation of intermediate frame choices in products of normalized overlaps. -/

open Filter Topology MeasureTheory Set Matrix FlagAreas.Geometry FlagAreas.Area
open scoped NNReal Matrix.Norms.Operator ComplexConjugate FlagAreas.Normal

@[expose] public noncomputable section

namespace FlagAreas.Transport

variable {n : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 m} {U : ℝ → Ω → Frame n} {X : ℝ → Ω → FullFlag n}
    {s t T : ℝ} {M : Mesh T} [IsProbabilityMeasure P]

def link (U V : Frame n) (j : Fin n) := unit (overlap U V j)

theorem overlap_change (U V : Frame n) (a b : Torus n) (j : Fin n) :
    overlap (U * phaseMatrix a) (V * phaseMatrix b) j =
      overlap U V j * ↑(b j / a j) := by
  rw [div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj]
  simp only [overlap,rotate_entry,map_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem unit_change {z : ℂ} (hz : z ≠ 0) (a : Circle) : unit (z * a) = unit z * a := by
  apply Circle.ext
  rw [unit_eq (mul_ne_zero hz (Circle.coe_ne_zero _)),Circle.coe_mul,unit_eq hz,
    norm_mul,Circle.norm_coe,mul_one]
  ring

@[simp] theorem link_self (U : Frame n) (j : Fin n) : link U U j = 1 := by
  simp [link,unit]

variable [NeZero n]

def gauge (U : Frame n) : Torus n := link (choose (flag U)) U

theorem restore (U : Frame n) : choose (flag U) * phaseMatrix (gauge U) = U := by
  obtain ⟨z,hz⟩ := (samePhases_iff _ _).mp ((flag_eq_iff _ _).mp (flag_choose (flag U)))
  have he : gauge U = z := by
    funext j
    rw [gauge,link]
    conv_lhs => arg 1; arg 2; rw [hz]
    have eq (V : Frame n) : overlap V (V * phaseMatrix z) j = (z j : ℂ) := by
      simp only [overlap,rotate_entry,← mul_assoc,← Finset.sum_mul]
      rw [show (∑ i, conj (V i j) * V i j) = 1 from overlap_self V j,one_mul]
    rw [eq]
    exact Circle.ext (by simpa using unit_mul (z j))
  rw [he,← hz]

def hop (X Y : FullFlag n) (j : Fin n) := (link (choose X) (choose Y) j)⁻¹

theorem hop_eq (U V : Frame n) (j : Fin n) (hn : overlap U V j ≠ 0) :
    hop (flag U) (flag V) j =
      gauge V j / gauge U j * (link U V j)⁻¹ := by
  have H := overlap_change (choose (flag U)) (choose (flag V)) (gauge U) (gauge V) j
  rw [restore,restore] at H
  have hz : overlap (choose (flag U)) (choose (flag V)) j ≠ 0 :=
    (mul_ne_zero_iff.mp (H ▸ hn : overlap (choose (flag U)) (choose (flag V)) j *
      ↑(gauge V j / gauge U j) ≠ 0)).1
  unfold hop link
  rw [H,unit_change hz]
  group

def travel (X : ℕ → FullFlag n) (m : ℕ) (j : Fin n) :=
  ∏ k ∈ Finset.range m, hop (X k) (X (k+1)) j

theorem travel_eq (V : ℕ → Frame n) (m : ℕ) (j : Fin n)
    (h : ∀ k, k < m → overlap (V k) (V (k+1)) j ≠ 0 ∧
      localAngle j (V k,V (k+1)) = (Complex.log (overlap (V k) (V (k+1)) j)).im) :
    travel (flag ∘ V) m j = gauge (V m) j / gauge (V 0) j *
      Circle.exp (-(∑ k ∈ Finset.range m, localAngle j (V k,V (k+1)))) := by
  induction m with
  | zero => simp [travel]
  | succ m ih =>
    rw [travel,Finset.prod_range_succ,← travel,ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      Function.comp_apply,Function.comp_apply,hop_eq _ _ _ (h m (Nat.lt_succ_self m)).1,
      Finset.sum_range_succ,(h m (Nat.lt_succ_self m)).2]
    simp only [link,unit,Complex.log_im,Circle.exp_neg,Circle.exp_add]
    rw [mul_mul_mul_comm,mul_comm (gauge (V m) j / gauge (V 0) j),div_mul_div_cancel]
    simp [mul_comm]

end FlagAreas.Transport
