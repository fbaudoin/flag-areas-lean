module

public import FlagAreas.Spectral.Reproduce

/-! A degree filtration of polynomial functions in barycentric coordinates. -/

open Filter Topology MeasureTheory Set Real FlagAreas.Endpoint FlagAreas.Dirichlet

@[expose] public noncomputable section

namespace FlagAreas.Spectral

variable {n : ℕ} {u x y : Coord n} {a t : ℝ} {d i : ℕ}
variable {Q : ℝ → ProbabilityMeasure (Coord n)} {μ : Measure (Coord n)} {s : ℝ}

inductive Poly {n : ℕ} (d : ℕ) : (Coord n → ℝ) → Prop
  | mon (k : Index n) (h : degree k ≤ d) : Poly d (power k)
  | add {f g} : Poly d f → Poly d g → Poly d (fun x => f x + g x)
  | scale {f} (c : ℝ) : Poly d f → Poly d (fun x => c * f x)

namespace Poly

variable {f g : Coord n → ℝ} {e : ℕ}

theorem continuous (hf : Poly d f) : Continuous f := by
  induction hf with
  | mon => unfold power;fun_prop
  | add _ _ h k => exact h.add k
  | scale _ _ h => exact continuous_const.mul h

theorem mono (hf : Poly d f) (h : d ≤ e) : Poly e f := by
  induction hf with
  | mon k hk => exact mon k (hk.trans h)
  | add _ _ h k => exact h.add k
  | scale c _ h => exact h.scale c

theorem const (c : ℝ) : Poly d (fun _ : Coord n => c) := by
  simpa [power] using (mon (n := n) (d := d) 0 (by simp [degree])).scale c

theorem coord (j : Fin n) : Poly 1 (fun x : Coord n => x j) := by
  have he : power (raiseIdx 0 j) = fun x => x j := by
    funext x
    rw [power_raise]
    simp [power]
  exact he ▸ mon (raiseIdx 0 j) (by simp [degree_raise,show degree (0 : Index n) = 0 by simp [degree]])

theorem sub (hf : Poly d f) (hg : Poly d g) : Poly d (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Coord n → ℝ}
    (h : ∀ i ∈ s, Poly d (F i)) : Poly d (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (n := n) (d := d) 0)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem mul (hf : Poly d f) (hg : Poly e g) : Poly (d+e) (fun x => f x * g x) := by
  induction hf with
  | mon k hk =>
    induction hg with
    | mon l hl =>
      simp_rw [← power_add]
      exact mon _ (by rw [degree_add];omega)
    | add _ _ h k => simp_rw [mul_add];exact h.add k
    | scale c _ h => simp_rw [mul_left_comm _ c];exact h.scale c
  | add _ _ h k => simp_rw [add_mul];exact h.add k
  | scale c _ h => simp_rw [mul_assoc];exact h.scale c

theorem pow (hf : Poly d f) (m : ℕ) : Poly (d*m) (fun x => f x ^ m) := by
  induction m with
  | zero => simp only [pow_zero];exact const _
  | succ m ih => simp only [Nat.mul_succ,pow_succ];exact ih.mul hf

theorem project_add (ref : Reference μ) (hn : 2 ≤ n) (u x : Coord n)
    (hf : Poly d f) (hg : Poly d g) (i : ℕ) :
    project μ u i (fun z => f z + g z) x = project μ u i f x + project μ u i g x := by
  have := ref.probability u (by omega)
  have hc := block_right u x (by omega) i
  have hs := (ref.law_inside u).mono fun _ hz => hz.simplex
  unfold project
  simp_rw [mul_add]
  exact integral_add (compact_int (hc.mul hf.continuous) hs) (compact_int (hc.mul hg.continuous) hs)

theorem project_zero (ref : Reference μ) (hn : 2 ≤ n) (u : Coord n) (hx : Simplex x)
    (hf : Poly d f) (hi : d < i) : project μ u i f x = 0 := by
  induction hf with
  | mon k hk => exact low_zero ref hn u hx k (hk.trans_lt hi)
  | add h k ih ik =>
    rw [project_add ref hn u x h k,ih,ik,add_zero]
  | scale c _ ih =>
    unfold project at *
    simp_rw [mul_left_comm _ c,integral_const_mul,ih,mul_zero]

theorem recover_poly (ref : Reference μ) (hn : 2 ≤ n) (u : Coord n) (hx : Simplex x)
    (hf : Poly d f) : ∑ i ∈ Finset.range (d+1), project μ u i f x = f x := by
  induction hf with
  | mon k hk => exact reproduce ref hn u hx k hk
  | add h k ih ik =>
    simp_rw [project_add ref hn u x h k,Finset.sum_add_distrib,ih,ik]
  | scale c _ ih =>
    unfold project at *
    simp_rw [mul_left_comm _ c,integral_const_mul,← Finset.mul_sum,ih]

end Poly

theorem draw_poly (g : Index n → ℝ) (k : Index n) (d : ℕ) :
    Poly d (fun x => draw x d k g) := by
  induction d generalizing k with
  | zero => exact Poly.const _
  | succ d ih =>
    simp only [draw]
    exact Poly.sum _ fun j _ => ((Poly.coord j).mul (ih _)).mono (by omega)

theorem block_poly (u x : Coord n) (i : ℕ) : Poly i (fun z => block u x z i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    simp_rw [block_eq _ _ _ i,div_eq_inv_mul]
    apply Poly.scale
    apply Poly.sub
    · rw [show kernel u i x = fun z => kernel u i z x from funext fun z => kernel_symm u x z i]
      exact draw_poly _ _ _
    · exact Poly.sum _ fun j hj => Poly.scale _ ((ih j (Finset.mem_range.mp hj)).mono
        (Finset.mem_range.mp hj).le)

end FlagAreas.Spectral
