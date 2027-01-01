module

public import FlagAreas.Endpoint.Positive
public import FlagAreas.Endpoint.Equations

/-! Positive monomial approximation of all Borel events on the simplex. -/

open Filter Topology MeasureTheory Set
open scoped unitInterval

@[expose] public noncomputable section

namespace FlagAreas.Endpoint

variable {n : ℕ}

open Classical in
def ind (s : Set (Coord n)) (x : Coord n) : ℝ := if x ∈ s then 1 else 0

def Good (s : Set (Coord n)) := Cone (ind s) ∧ Cone (fun x => 1 - ind s x)

variable {s t : Set (Coord n)}

theorem good_empty : Good (∅ : Set (Coord n)) := by
  have he : ind (∅ : Set (Coord n)) = fun _ => 0 := by funext; simp [ind]
  simp only [Good,he,sub_zero]
  exact ⟨Cone.const le_rfl,Cone.one⟩

theorem Good.compl (h : Good s) : Good sᶜ := by
  have he (x : Coord n) : ind sᶜ x = 1 - ind s x := by
    by_cases hx : x ∈ s <;> simp [ind,hx]
  simp only [Good,funext he,sub_sub_cancel]
  exact h.symm

theorem Good.union (h : Good s) (k : Good t) : Good (s ∪ t) := by
  constructor
  · apply (h.1.add (h.2.mul k.1)).congr
    intro x _
    unfold ind; split_ifs <;> simp_all
  · apply (h.2.mul k.2).congr
    intro x _
    unfold ind; split_ifs <;> simp_all

theorem good_iUnion (S : ℕ → Set (Coord n)) (h : ∀ i, Good (S i)) : Good (⋃ i, S i) := by
  let T (k : ℕ) := ⋃ i < k, S i
  have hg (k : ℕ) : Good (T k) := by
    induction k with
    | zero => simpa [T] using (good_empty (n := n))
    | succ k ih =>
      have he : T (k+1) = T k ∪ S k := by
        ext x
        simp only [T,mem_iUnion,mem_union,Nat.lt_succ_iff_lt_or_eq]
        grind
      rw [he]
      exact ih.union (h k)
  have he (x : Coord n) :
      Tendsto (fun k => ind (T k) x) atTop (𝓝 (ind (⋃ i, S i) x)) := by
    apply tendsto_const_nhds.congr'
    by_cases hx : x ∈ ⋃ i, S i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      filter_upwards [eventually_gt_atTop i] with k hk
      have hk' : x ∈ T k := mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hk,hi⟩⟩
      simp only [ind,hx,hk',↓reduceIte]
    · have h' : ∀ i, x ∉ S i := by simpa using hx
      exact .of_forall fun k => by simp [ind,T,h']
  exact ⟨.lim _ 1 (fun k => (hg k).1) (fun k x _ => by unfold ind; split <;> simp)
      (fun x _ => he x),
    .lim _ 1 (fun k => (hg k).2) (fun k x _ => by unfold ind; split <;> simp)
      (fun x _ => tendsto_const_nhds.sub (he x))⟩

@[instance_reducible] def goodSpace (n : ℕ) : MeasurableSpace (Coord n) where
  MeasurableSet' := Good
  measurableSet_empty := good_empty
  measurableSet_compl _ := Good.compl
  measurableSet_iUnion := good_iUnion

theorem Good.coord (j : Fin n) (r : ℝ) : Good {x : Coord n | r < x j} := by
  let φ (k : ℕ) : C(I,ℝ) := ⟨fun a => min 1 (max 0 (k * ((a:ℝ)-r))), by fun_prop⟩
  have hb (k : ℕ) (a : I) : φ k a ∈ I := by
    change min 1 (max 0 _) ∈ Icc (0:ℝ) 1
    constructor <;> simp
  have hl (x : Coord n) (hx : Simplex x) :
      Tendsto (fun k => φ k (clip (x j))) atTop (𝓝 (ind {y : Coord n | r < y j} x)) := by
    apply tendsto_const_nhds.congr'
    by_cases hr : r < x j
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (1/(x j-r)))] with k hk
      have h := (div_le_iff₀ (sub_pos.mpr hr)).mp hk
      simp [ind,hr,φ,clip_eq (hx.1 j),min_eq_left h]
    · exact .of_forall fun k => by
        have h := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) k)
          (sub_nonpos.mpr (le_of_not_gt hr))
        simp [ind,hr,φ,clip_eq (hx.1 j),max_eq_left h]
  constructor
  · refine .lim _ 1 (fun k => Cone.continuous_coord j (φ k) (hb k)) ?_ hl
    intro k x _
    rw [Real.norm_of_nonneg (hb k _).1]
    exact (hb k _).2
  · have hc (k : ℕ) (a : I) : 1 - φ k a ∈ I :=
      ⟨sub_nonneg.mpr (hb k a).2, sub_le_self _ (hb k a).1⟩
    refine .lim _ 1 (fun k => Cone.continuous_coord j
      ⟨fun a => 1 - φ k a, by fun_prop⟩ (hc k)) ?_ (fun x hx => tendsto_const_nhds.sub (hl x hx))
    intro k x _
    exact (Real.norm_of_nonneg (hc k _).1).le.trans (hc k _).2

theorem good_of_measurable (hs : MeasurableSet s) : Good s := by
  have hm : @Measurable (Coord n) (Coord n) (goodSpace n) _ id := by
    let : MeasurableSpace (Coord n) := goodSpace n
    apply Measurable.of_eval
    intro j
    exact measurable_of_Ioi fun r => Good.coord j r
  exact hm hs

end FlagAreas.Endpoint
